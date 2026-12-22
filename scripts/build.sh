#!/bin/sh
# Offline build of the formalization. The prebuilt dependencies in .lake/packages are write-protected,
# so a failure to read one of them (for example when the machine runs out of open files) can never
# make Lake delete or rebuild it. Arguments are passed to `lake build`:
#
#     sh scripts/build.sh                                  # everything
#     sh scripts/build.sh +MotivicDualitySection2.Point    # one module
#
# Dependency warnings are dropped. Each run has its own log, so that several sessions can build at the same time;
# the log of the run that finished last is kept as .lake/build.log.
root=$(cd "$(dirname "$0")/.." && pwd -P)
last="$root/.lake/build.log"
log="$last.$$"
profile="(version 1)(allow default)(deny network*)(deny file-write* (subpath \"$root/.lake/packages\"))"
cd "$root" || exit 1
try=1
while :; do
  sandbox-exec -p "$profile" lake build "$@" >"$log" 2>&1
  code=$?
  [ $code -eq 0 ] && break
  grep -qi "too many open files\|file table overflow" "$log" || break
  [ $try -ge 5 ] && break
  try=$((try + 1))
  sleep 20
done
awk '/^[⚠✖✔ℹ]/{own = /MotivicDuality/ || /^✖/} own || /^error|^Some required|^- |^Build completed/' "$log" |
  grep -v "designed for use with the module system" | grep -v "^✔\|^trace:\|^⚠.*Ran \|^⚠.*Replayed "
mv -f "$log" "$last"
echo "lake build: exit code $code (attempts: $try)"
exit $code
