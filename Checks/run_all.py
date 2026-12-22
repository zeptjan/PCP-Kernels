"""Run the supplementary checks from any working directory."""
from pathlib import Path
import subprocess
import sys

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all assertions are checked")
    directory = Path(__file__).resolve().parent
    for script in ("witnesses", "drawing", "variable_tests", "parity", "short_tests", "size_tests",
                   "test_two_colour", "compare_article", "sink_choice", "exit_audit"):
        print("\n==", script, "==", flush=True)
        subprocess.run([sys.executable, "-X", "utf8", "-B", script + ".py"], cwd=directory, check=True)
    print("\nAll supplementary checks passed.")
