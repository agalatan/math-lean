# replay.sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=".:$(lake env printenv LEAN_PATH)"
python3 replay.py BurnsideFiniteness > Replay.mk
make -f Replay.mk
