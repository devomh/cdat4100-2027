# Makes the project `share` in a folder: sh colleague.sh <folder>
set -e
here=$(cd "$(dirname "$0")" && pwd)
cd "$1"
mkdir share
cd share
git init -q
git config user.name "A colleague"
git config user.email colleague@example.com
git config commit.gpgsign false
cp "$here/lakefile.toml" "$here/lean-toolchain" .
cp "$here/share/Contract.lean" "$here/share/comparator.json" .
git add Contract.lean comparator.json lakefile.toml lean-toolchain
git commit -q -m "The reviewed contract"
git tag -a contract-v1 -m "Reviewed by Rosa, 2027-04-20"
cp "$here/share/Work.lean" "$here/share/Refused.lean" .
git add Work.lean Refused.lean
git commit -q -m "The function, and two faulty candidates"
judged=$(git log -1 --format=%H)
frozen=$(git log -1 --format=%H contract-v1)
sed "s/NUMBER/$judged/; s/TAGGED/$frozen/" "$here/share/report.txt" > report.txt
lake build > build.txt 2>&1
lake comparator > judge.txt 2>&1
git add report.txt build.txt judge.txt
git commit -q -m "The report"
git tag -a review-1 -m "For lesson 29"
echo "Made: $(pwd)"
