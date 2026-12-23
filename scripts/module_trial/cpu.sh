# cpu.sh LABEL TREE : clean build of AA in TREE (fresh build dir), CPU and wall
. /tmp/claude-0/s/495110456057/scratchpad/scripts/env.sh; cd $2
[ -d .lake/build ] && mv .lake/build .lake/build.keep
( time lake build $(cat $S/AA.txt) ) > $S/logs/cpu_$1.log 2>&1
echo "$1 $(grep -E '^(real|user|sys)' $S/logs/cpu_$1.log | tr '\n' ' ') lib $(du -sm .lake/build/lib | cut -f1)MB olean $(find .lake/build/lib -name '*.olean' | xargs cat | wc -c) private $(find .lake/build/lib -name '*.olean.private' | xargs -r cat | wc -c) ir $(du -sm .lake/build/ir | cut -f1)MB" >> $S/cpu.txt
rm -rf .lake/build; mv .lake/build.keep .lake/build
