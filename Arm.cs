using System;
using System.Collections.Generic;
using System.IO;

namespace BmsAyar
{
    // One editable/displayable firmware parameter.
    public class FwParam
    {
        public string Key;
        public string Label;     // Turkish UI label
        public string Unit;      // mV, °C, sn, adet
        public long Def;         // factory default value (from config.h)
        public int Width = 2;    // bytes, little-endian
        public long Min, Max;    // safe edit range (inclusive); if Min==Max => read-only
        public string Locator = "none";  // "unique" | "after" | "none"
        public string AfterKey;  // anchor key for "after"
        public int AfterDelta;   // byte delta from anchor address

        public bool Found;       // located in this specific file?
        public uint Addr;        // resolved flash address
        public long Value;       // current value read from the image (if Found), else Def
        public bool Editable { get { return Found && Min != Max; } }
        public bool ReadOnly { get { return !Editable; } }
    }

    // A loadable firmware image (ELF or Motorola S-record), stored as sparse regions.
    public class FwImage
    {
        class Region { public uint Base; public byte[] D; public uint FileOff; public bool Mapped; }

        readonly List<Region> regs = new List<Region>();
        public string Kind;              // "elf" | "mot"
        public bool CanSave;             // true for ELF (file-offset mapping known)
        byte[] orig;                     // original file bytes (patched in place for save)

        public uint Base { get { uint m = uint.MaxValue; foreach (var r in regs) if (r.Base < m) m = r.Base; return m == uint.MaxValue ? 0 : m; } }
        public long Length { get { long n = 0; foreach (var r in regs) n += r.D.Length; return n; } }
        // Primary (largest) region's bytes — for size checks / display.
        public byte[] Data { get { Region big = null; foreach (var r in regs) if (big == null || r.D.Length > big.D.Length) big = r; return big == null ? new byte[0] : big.D; } }

        Region Owner(uint addr, int w) { foreach (var r in regs) if (addr >= r.Base && (ulong)addr + (ulong)w <= (ulong)r.Base + (ulong)r.D.Length) return r; return null; }
        public bool InRange(uint addr, int w) { return Owner(addr, w) != null; }

        public long Read(uint addr, int w)
        {
            var r = Owner(addr, w); if (r == null) throw new ArgumentOutOfRangeException();
            int o = (int)(addr - r.Base); long v = 0;
            for (int k = 0; k < w; k++) v |= (long)r.D[o + k] << (8 * k);
            return v;
        }

        public void Write(uint addr, long val, int w)
        {
            var r = Owner(addr, w); if (r == null) throw new ArgumentOutOfRangeException();
            int o = (int)(addr - r.Base);
            for (int k = 0; k < w; k++) r.D[o + k] = (byte)((val >> (8 * k)) & 0xFF);
            if (CanSave && r.Mapped)
            {
                int fo = (int)(r.FileOff + (addr - r.Base));
                for (int k = 0; k < w; k++) orig[fo + k] = (byte)((val >> (8 * k)) & 0xFF);
            }
        }

        public void WriteBytes(uint addr, byte[] bytes)
        {
            for (int k = 0; k < bytes.Length; k++) Write(addr + (uint)k, bytes[k], 1);
        }

        // Embed a stamp payload into a run of 0xFF padding (never overwrites real content).
        // Picks the last qualifying run in a savable/mapped region. Returns false if none fits.
        public bool TryEmbedStamp(byte[] payload, out uint addr)
        {
            addr = 0;
            if (!CanSave || payload == null || payload.Length == 0) return false;
            bool found = false; uint bestBase = 0; int bestOff = -1;
            foreach (var r in regs)
            {
                if (!r.Mapped) continue;
                var d = r.D; int runStart = -1;
                for (int i = 0; i <= d.Length; i++)
                {
                    bool ff = i < d.Length && d[i] == 0xFF;
                    if (ff) { if (runStart < 0) runStart = i; }
                    else
                    {
                        if (runStart >= 0 && i - runStart >= payload.Length)
                        { found = true; bestBase = r.Base; bestOff = runStart; }
                        runStart = -1;
                    }
                }
            }
            if (!found) return false;
            addr = bestBase + (uint)bestOff;
            WriteBytes(addr, payload);
            return true;
        }

        // Scan all regions for an embedded stamp; returns its text or null.
        public string ReadEmbeddedStamp()
        {
            foreach (var r in regs)
            {
                string s = Stamp.Read(r.D);
                if (s != null) return s;
            }
            return null;
        }

        public List<uint> Find(long val, int w, int cap)
        {
            var hits = new List<uint>();
            foreach (var r in regs)
            {
                var d = r.D;
                for (int i = 0; i + w <= d.Length; i++)
                {
                    long v = 0; for (int k = 0; k < w; k++) v |= (long)d[i + k] << (8 * k);
                    if (v == val) { hits.Add(r.Base + (uint)i); if (hits.Count >= cap) return hits; }
                }
            }
            return hits;
        }

        public void SaveTo(string path)
        {
            if (!CanSave) throw new InvalidOperationException("Bu dosya biçimi için kaydetme desteklenmiyor.");
            File.WriteAllBytes(path, orig);
        }

        static ushort U16(byte[] b, int o) { return (ushort)(b[o] | (b[o + 1] << 8)); }
        static uint U32(byte[] b, int o) { return (uint)(b[o] | (b[o + 1] << 8) | (b[o + 2] << 16) | (b[o + 3] << 24)); }

        public static FwImage Load(string path)
        {
            var b = File.ReadAllBytes(path);
            if (b.Length > 4 && b[0] == 0x7F && b[1] == 0x45 && b[2] == 0x4C && b[3] == 0x46) return LoadElf(b);
            return LoadMot(b);
        }

        static FwImage LoadElf(byte[] b)
        {
            var img = new FwImage { Kind = "elf", CanSave = true, orig = b };
            uint phoff = U32(b, 0x1C); ushort phentsize = U16(b, 0x2A), phnum = U16(b, 0x2C);
            for (int i = 0; i < phnum; i++)
            {
                int p = (int)(phoff + i * phentsize);
                uint ptype = U32(b, p), poff = U32(b, p + 4), pvaddr = U32(b, p + 8), ppaddr = U32(b, p + 12), pfilesz = U32(b, p + 16);
                if (ptype == 1 && pfilesz > 0)
                {
                    uint baseA = ppaddr != 0 ? ppaddr : pvaddr;
                    var d = new byte[pfilesz];
                    Array.Copy(b, (int)poff, d, 0, (int)pfilesz);
                    img.regs.Add(new Region { Base = baseA, D = d, FileOff = poff, Mapped = true });
                }
            }
            if (img.regs.Count == 0) throw new InvalidDataException("ELF içinde yüklenebilir segment yok.");
            return img;
        }

        static int Hx(byte[] b, int o, int n) { int v = 0; for (int i = 0; i < n; i++) { int c = b[o + i]; int d = c <= '9' ? c - '0' : (c | 0x20) - 'a' + 10; v = (v << 4) | d; } return v; }

        static FwImage LoadMot(byte[] raw)
        {
            var img = new FwImage { Kind = "mot", CanSave = false };
            var map = new SortedDictionary<uint, byte>();
            int i = 0;
            while (i < raw.Length)
            {
                while (i < raw.Length && raw[i] != (byte)'S') i++;
                if (i + 4 > raw.Length) break;
                char t = (char)raw[i + 1];
                int count = Hx(raw, i + 2, 2);
                int addrBytes = t == '1' ? 2 : t == '2' ? 3 : t == '3' ? 4 : 0;
                if (addrBytes > 0)
                {
                    uint addr = (uint)Hx(raw, i + 4, addrBytes * 2);
                    int dataLen = count - addrBytes - 1;
                    int doff = i + 4 + addrBytes * 2;
                    for (int d = 0; d < dataLen; d++) map[(uint)(addr + d)] = (byte)Hx(raw, doff + d * 2, 2);
                }
                i += 2 + 2 + count * 2;
            }
            if (map.Count == 0) throw new InvalidDataException("S-record içinde veri yok.");
            // Group contiguous runs (gap > 256 bytes starts a new region) to stay sparse.
            uint runStart = 0, prev = 0; var buf = new List<byte>(); bool have = false;
            foreach (var kv in map)
            {
                if (!have) { runStart = kv.Key; prev = kv.Key; buf.Clear(); buf.Add(kv.Value); have = true; continue; }
                if (kv.Key == prev + 1) { buf.Add(kv.Value); prev = kv.Key; }
                else if (kv.Key > prev + 1 && kv.Key - prev <= 256) { for (uint g = prev + 1; g < kv.Key; g++) buf.Add(0xFF); buf.Add(kv.Value); prev = kv.Key; }
                else { img.regs.Add(new Region { Base = runStart, D = buf.ToArray(), Mapped = false }); runStart = kv.Key; prev = kv.Key; buf = new List<byte>(); buf.Add(kv.Value); }
            }
            if (have) img.regs.Add(new Region { Base = runStart, D = buf.ToArray(), Mapped = false });
            return img;
        }
    }

    public static class FwModels
    {
        public static List<FwParam> Candidates(string model)
        {
            var L = new List<FwParam>();
            if (model == "V10" || model == "V11" || model == "V12" || model == "V15")
            {
                bool v11fam = model != "V10";
                long full = model == "V10" ? 4200 : 4170;
                if (v11fam)
                {
                    L.Add(new FwParam { Key = "release", Label = "Şarjı sürdür eşiği", Unit = "mV", Def = 4100, Min = 3000, Max = 4250, Locator = "unique" });
                    L.Add(new FwParam { Key = "full", Label = "Tam şarj voltajı", Unit = "mV", Def = full, Min = 3150, Max = 4250, Locator = "after", AfterKey = "release", AfterDelta = 4 });
                }
                else
                {
                    L.Add(new FwParam { Key = "full", Label = "Tam şarj voltajı", Unit = "mV", Def = full, Min = 3150, Max = 4250, Locator = "none" });
                }
                L.Add(new FwParam { Key = "ov", Label = "Aşırı voltaj trip", Unit = "mV", Def = 4250, Min = 3150, Max = 4700, Locator = "unique" });
                L.Add(new FwParam { Key = "uv", Label = "Düşük voltaj trip", Unit = "mV", Def = 2450, Min = 1700, Max = 3000, Locator = "after", AfterKey = "ov", AfterDelta = 8 });
                L.Add(new FwParam { Key = "disch", Label = "Deşarj alt voltaj", Unit = "mV", Def = 2500, Min = 0, Max = 0 });
                L.Add(new FwParam { Key = "lowchg", Label = "Şarj için en düşük voltaj", Unit = "mV", Def = 2000, Min = 0, Max = 0 });
                L.Add(new FwParam { Key = "maxtemp", Label = "Maks. paket sıcaklığı", Unit = "°C", Def = 70, Min = 0, Max = 0 });
                L.Add(new FwParam { Key = "minchgtemp", Label = "Min. şarj sıcaklığı", Unit = "°C", Def = 0, Min = 0, Max = 0 });
                L.Add(new FwParam { Key = "mindistemp", Label = "Min. deşarj sıcaklığı", Unit = "°C", Def = -40, Min = 0, Max = 0 });
            }
            return L;
        }

        public static List<FwParam> Locate(FwImage img, string model)
        {
            var list = Candidates(model);
            var byKey = new Dictionary<string, FwParam>();
            foreach (var p in list) byKey[p.Key] = p;
            foreach (var p in list)
            {
                if (p.Locator == "unique")
                {
                    var hits = img.Find(p.Def, p.Width, 3);
                    if (hits.Count == 1) { p.Addr = hits[0]; p.Found = true; p.Value = img.Read(p.Addr, p.Width); }
                }
            }
            foreach (var p in list)
            {
                if (p.Locator == "after" && byKey.ContainsKey(p.AfterKey))
                {
                    var anc = byKey[p.AfterKey];
                    if (anc.Found)
                    {
                        uint addr = (uint)(anc.Addr + p.AfterDelta);
                        if (img.InRange(addr, p.Width))
                        {
                            long v = img.Read(addr, p.Width);
                            if (v == p.Def) { p.Addr = addr; p.Found = true; p.Value = v; }
                        }
                    }
                }
            }
            foreach (var p in list) if (!p.Found) p.Value = p.Def;
            return list;
        }
    }
}
