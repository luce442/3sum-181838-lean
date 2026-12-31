#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
mkdir -p logs
lean --version | tee logs/lean-version.txt
grep -Fq 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 logs/lean-version.txt
echo '4291e3f05781cea42f9d672ff73ceac1f6d1a0c3021038e94372fa8f7e1ad987  Submission/EndStatement.lean' | sha256sum -c - | tee logs/statement.txt
git -C .lake/packages/mathlib rev-parse HEAD | tee logs/mathlib.txt
grep -Fxq 0df444a360eaa60ab8c11dca51a86af692955474 logs/mathlib.txt
lake build 2>&1 | tee logs/build.log
lake env lean Submission.lean 2>&1 | tee logs/entry.log
lake env lean checks/Exact.lean 2>&1 | tee logs/exact.log
python3 - <<'PY'
import re
m=re.findall(r"'Race.bound' depends on axioms:\s*\[([^\]]*)\]",open('logs/exact.log').read())
if len(m)!=1 or sorted(map(str.strip,m[0].split(',')))!=sorted(['propext','Classical.choice','Quot.sound']):
    raise SystemExit('Axiom audit failed')
PY
lake env leanchecker --fresh -v Submission 2>&1 | tee logs/replay.log
echo 'All commands succeeded.' | tee -a logs/replay.log
