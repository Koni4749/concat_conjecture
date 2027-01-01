"""Unified exact verification runner for the repository.

Default mode (~15s): builds all 3 C kernels, checks all 215 multi-base solutions in exact
rational arithmetic, verifies proportional prefix Theorems P5-P9 (13 infinite 5-power towers,
1 <= e <= 4,000 incl. Lucas witness for p_19, min(k0,t0) > 10^30) and Branch A2 m3=4 Tier D
Mod-27 3-adic theorem (A2-15), verifies Case B Theorems P10-P16 & Barriers B-PP1-B-PP4 (incl.
3 new a=10^e towers m in {37,49,89}, 49/50 odd m <= 99, exact Fraction polytope/blind-spot/LFL
gaps), and runs built-in self-tests for the 10-singleton, Branch A2 (b1=2, m3=4), and
Branch A2 (b1=1, m3=4, incl. full Tier A 4,017/4,017 pairs) verifiers.

Pass `--full-singletons` to run the full 6 <= e3 <= 500 sweep across all 10 singletons (~40s).
"""
import argparse
import subprocess
import sys
import time
from pathlib import Path

VERIFY_DIR = Path(__file__).resolve().parent
ROOT_DIR = VERIFY_DIR.parent


def run_step(label: str, cmd: list[str]) -> bool:
    t0 = time.time()
    proc = subprocess.run(cmd, cwd=str(ROOT_DIR), capture_output=True, text=True, encoding="utf-8", errors="replace")
    dt = time.time() - t0
    ok = proc.returncode == 0
    lines = [l.strip() for l in (proc.stdout if ok else (proc.stderr or proc.stdout)).splitlines() if l.strip()]
    tail = lines[-1] if lines else ""
    print(f"[{'PASS' if ok else 'FAIL'}] {label:42s} ({dt:5.2f}s) | {tail}")
    if not ok and proc.stderr:
        print(proc.stderr.strip(), file=sys.stderr)
    return ok


def main() -> int:
    parser = argparse.ArgumentParser(description="Run all exact verification checks")
    parser.add_argument("--full-singletons", action="store_true", help="Run full e3 <= 500 sweep (~40s)")
    args = parser.parse_args()

    t_all = time.time()
    steps = [
        ("build_kernels.py", [sys.executable, str(VERIFY_DIR / "kernels" / "build_kernels.py")]),
        ("verify_multibase_215.py", [sys.executable, str(VERIFY_DIR / "verify_multibase_215.py")]),
        ("verify_proportional_prefix_p5_p9.py", [sys.executable, str(VERIFY_DIR / "verify_proportional_prefix_p5_p9.py")]),
        (
            "verify_proportional_prefix_caseB_attack.py",
            [sys.executable, str(VERIFY_DIR / "verify_proportional_prefix_caseB_attack.py")],
        ),
        (
            "verify_singletons10_m6_500.py",
            [sys.executable, str(VERIFY_DIR / "verify_singletons10_m6_500.py")]
            + ([] if args.full_singletons else ["--selftest-only"]),
        ),
        (
            "verify_a2_b1_2_m3_4.py",
            [sys.executable, str(VERIFY_DIR / "verify_a2_b1_2_m3_4.py"), "--selftest-only"],
        ),
        (
            "verify_a2_b1_1_m3_4.py",
            [sys.executable, str(VERIFY_DIR / "verify_a2_b1_1_m3_4.py"), "--selftest-only"],
        ),
    ]

    passed = sum(1 for label, cmd in steps if run_step(label, cmd))
    total = len(steps)
    print(f"\nSUMMARY: {passed}/{total} passed in {time.time() - t_all:.2f}s (ZERO FLOATS).")
    return 0 if passed == total else 1


if __name__ == "__main__":
    raise SystemExit(main())
