"""Build and smoke-test native exact-integer C kernels in `verify/kernels/`.

Cross-platform (.so on Linux, .dylib on macOS, .dll on Windows). Uses `CC` env var
if set, else `clang` or `gcc` on PATH.
"""
import ctypes
import os
import shutil
import subprocess
import sys
from pathlib import Path

KERNELS_DIR = Path(__file__).resolve().parent

KERNELS = [
    ("qr_sieve_12p.c", "qr_sieve_12p", ["init_qr12", "sieve_quad_12p"], "init_qr12"),
    ("cover_sieve_m34.c", "cover_sieve_m34", ["init_tables", "sieve_q_range_m34"], "init_tables"),
    ("cover_sieve_b11_m34.c", "cover_sieve_b11_m34", ["init_tables", "sieve_q_range_b11_m34"], "init_tables"),
]


def lib_ext() -> str:
    if os.name == "nt":
        return ".dll"
    if sys.platform == "darwin":
        return ".dylib"
    return ".so"


def find_compiler() -> tuple[str, list[str]]:
    env_cc = os.environ.get("CC")
    if env_cc:
        extra = [] if os.name == "nt" else ["-fPIC"]
        if os.name == "nt" and "gcc" in Path(env_cc).stem.lower():
            extra.append("-static-libgcc")
        return env_cc, extra
    for name in ("clang", "gcc"):
        found = shutil.which(name)
        if found:
            extra = [] if os.name == "nt" else ["-fPIC"]
            if os.name == "nt" and "gcc" in Path(found).stem.lower():
                extra.append("-static-libgcc")
            return found, extra
    # Optional Windows fallback: Lean 4 elan-bundled clang via ELAN_HOME or ~/.elan
    if os.name == "nt":
        elan_home = os.environ.get("ELAN_HOME")
        candidates = []
        if elan_home:
            candidates.append(Path(elan_home) / "toolchains")
        candidates.append(Path.home() / ".elan" / "toolchains")
        for tc_root in candidates:
            if not tc_root.is_dir():
                continue
            for tc in sorted(tc_root.iterdir(), reverse=True):
                cc = tc / "bin" / "clang.exe"
                inc = tc / "include" / "clang"
                if cc.is_file():
                    extra = ["-I", str(inc)] if inc.is_dir() else []
                    return str(cc), extra
    raise RuntimeError(
        "No C compiler found. Install clang or gcc (or set CC=/path/to/compiler)."
    )


def build_all() -> int:
    compiler, extra = find_compiler()
    ext = lib_ext()
    print(f"Using C compiler: {compiler}")

    for src_name, stem, symbols, init_fn in KERNELS:
        src = KERNELS_DIR / src_name
        out = KERNELS_DIR / f"{stem}{ext}"
        if not src.is_file():
            raise FileNotFoundError(f"Missing kernel source: {src}")
        cmd = [compiler, "-O3", "-shared", *extra, str(src), "-o", str(out)]
        print(f"  Compiling {src_name} -> {out.name} ...", flush=True)
        res = subprocess.run(cmd, capture_output=True, text=True)
        if res.returncode != 0:
            print(res.stdout)
            print(res.stderr, file=sys.stderr)
            raise RuntimeError(f"Failed compiling {src_name} (exit {res.returncode})")

        lib = ctypes.CDLL(str(out))
        for sym in symbols:
            if not hasattr(lib, sym):
                raise RuntimeError(f"Missing exported symbol '{sym}' in {out.name}")
        if init_fn is not None:
            fn = getattr(lib, init_fn)
            fn.argtypes = []
            fn.restype = ctypes.c_int
            rc = fn()
            if rc < 0:
                raise RuntimeError(f"{out.name}.{init_fn}() failed with rc={rc}")
            print(f"    OK ({out.stat().st_size:,} B, {init_fn}()={rc})")

    print(f"ALL {len(KERNELS)} C KERNELS COMPILED AND VERIFIED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(build_all())
