# Makes the project `elevator` in a folder: sh colleague.sh <folder>
set -e
here=$(cd "$(dirname "$0")" && pwd)
cd "$1"
mkdir elevator
cd elevator
git init -q
git config user.name "A colleague"
git config user.email colleague@example.com
git config commit.gpgsign false
cp "$here/Rules.lean" "$here/Contract.lean" "$here/comparator.json" .
cp "$here/lakefile.toml" "$here/lean-toolchain" .
git add Rules.lean Contract.lean comparator.json lakefile.toml lean-toolchain
git commit -q -m "The reviewed contract"
git tag -a contract-v1 -m "Reviewed by Rosa, 2027-04-20"
echo "Rosa. The commit of contract-v1:" > review.txt
git log -1 --format=%H contract-v1 >> review.txt
cp "$here/Work.lean" "$here/Refused.lean" .
git add Work.lean Refused.lean review.txt
git commit -q -m "The function, and two faulty candidates"
sed 's/:= 8/:= 10/' "$here/Rules.lean" > Rules.lean
git add Rules.lean
git commit -q -m "The new elevator"
sed 's/grind \[board\]/grind [board, places]/' "$here/Work.lean" > Work.lean
echo "Made: $(pwd)"
