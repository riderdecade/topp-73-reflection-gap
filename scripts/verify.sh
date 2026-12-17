#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# Git Bash can resolve python3 to the Windows Store launcher.
for interpreter in python python3; do
  if "$interpreter" -c 'import sys; sys.exit(sys.version_info < (3, 6))' 2>/dev/null; then
    exec "$interpreter" scripts/verify.py "$@"
  fi
done
echo "Python 3.6 or later is required to run scripts/verify.py." >&2
exit 1
