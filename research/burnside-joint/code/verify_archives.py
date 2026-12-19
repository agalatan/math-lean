# research/burnside-joint/code/verify_archives.py
"""Optional provenance check. Never extract or execute an archived file."""
import argparse
import csv
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
PACKETS = ("Collision", "Shift", "Mixed", "Membership", "Joint")


def verify(directory, packet):
    record = ROOT if packet == "Joint" else ROOT.parent / "burnside-5" / "code" / packet.lower()
    with (record / "original.tsv").open(encoding="utf-8", newline="") as stream:
        entries = list(csv.DictReader(stream, delimiter="\t"))
    expected = {e["name"]: (int(e["bytes"]), e["sha256"]) for e in entries}
    if len(expected) != len(entries):
        raise ValueError(f"{packet}: duplicate manifest filename")

    def check(name, data):
        if expected.pop(name, None) != (len(data), sha256(data).hexdigest()):
            raise ValueError(f"{packet}: unexpected, duplicate or changed file {name}")

    base = "Burnside-" + packet
    archive = base + ".zip"
    data = (directory / archive).read_bytes()
    check(archive, data)
    with ZipFile(BytesIO(data)) as z:
        for member in z.infolist():
            if member.is_dir():
                continue
            prefix = base + "/"
            if not member.filename.startswith(prefix):
                raise ValueError(f"{packet}: bad prefix {member.filename}")
            check(member.filename[len(prefix):], z.read(member))
    if expected:
        raise ValueError(f"{packet}: missing {sorted(expected)}")
    print(f"{archive} and {len(entries) - 1} members match {record.name}/original.tsv")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory containing the original ZIPs")
    parser.add_argument("--only", choices=PACKETS, help="check a single packet")
    args = parser.parse_args()
    for name in ([args.only] if args.only else PACKETS):
        verify(args.directory, name)
