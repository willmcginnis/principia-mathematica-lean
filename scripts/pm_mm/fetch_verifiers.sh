#!/usr/bin/env bash
# fetch_verifiers.sh DIR: fetch and build, into DIR, the three Metamath verifiers that tests/test_pm_mm.py
# runs on metamath/pm.mm and metamath/pm-unfolded.mm in CI (.github/workflows/check.yml), each from its
# upstream repository at the commit pinned below:
#
#   DIR/metamath      metamath.exe, built with gcc from the C sources of metamath-exe, as its README says
#   DIR/checkmm       checkmm, built with g++ from the single file checkmm.cpp (its sha256 is checked)
#   DIR/mmverify.py   mmverify.py, a single Python file, run with python3 (its sha256 is checked)
#
# Nothing of theirs is kept in this repository: each is fetched when this script runs. The licences, as
# each project states them: metamath-exe is GPL-2.0-or-later (LICENSE.TXT; the header of src/metamath.c),
# checkmm.cpp is dedicated to the public domain under CC0 1.0 (its header), mmverify.py is MIT (its header
# and LICENSE).
#
# Needs git, curl, gcc, g++ and sha256sum; no credentials. A DIR that already holds a build is reused only
# if DIR/pins.txt names these pins, the two fetched files have their pinned sha256, and the two binaries have
# the sha256 this script recorded when it built them (DIR/built.sha256, which must list exactly those
# two); otherwise everything is fetched
# again and built, metamath.exe from a clean checkout of the pinned commit (local edits and untracked files
# removed). These checks find a cached binary that was changed or replaced after its build; they do not find
# one replaced together with its record. The CI cache is keyed on this file.
# On success prints the three settings tests/test_pm_mm.py reads (PM_MM_METAMATH=..., PM_MM_CHECKMM=...,
# PM_MM_MMVERIFY=...); exits 1 if a fetch, a checksum or a build fails, 2 on a usage error.
set -uo pipefail

# The pins: each repository's default-branch head, read on 2026-11-29 with `git ls-remote`. Change them
# here only; docs/PM_MM.md names them and tests/test_pm_mm.py checks that it names these.
METAMATH_EXE_REPO=https://github.com/metamath/metamath-exe
METAMATH_EXE_COMMIT=580b4bd5ae6f2a0d746398b0033cddccba1b418b
CHECKMM_REPO=https://github.com/EricSchmidt-119/checkmm
CHECKMM_COMMIT=c1c7245365894996c272ae29cc6bd27cfa47a714
CHECKMM_SHA256=c90add1f3cf142cc38c8bf6c3f0fa7879a3ed7c9ceee2d67a8ca91f898f62af1
MMVERIFY_REPO=https://github.com/david-a-wheeler/mmverify.py
MMVERIFY_COMMIT=63a2aa3815cd5bf67892dbfc7f2048cbb177524c
MMVERIFY_SHA256=a1586636b9f3b8378932e129a1a8299dab8ad39098eca22480583947d1f644b8

die() { printf 'fetch_verifiers: %s\n' "$*" >&2; exit "${2:-1}"; }
log() { printf '%s fetch_verifiers: %s\n' "$(date -u +%FT%TZ)" "$*" >&2; }
(( $# == 1 )) || die "usage: $0 DIR" 2
mkdir -p "$1/src" || die "cannot create $1"
dir=$(cd "$1" && pwd) || die "cannot enter $1"

# A raw file of a GitHub repository at a commit: github.com/OWNER/REPO -> raw.githubusercontent.com.
raw() { printf '%s/%s/%s\n' "${1/github.com/raw.githubusercontent.com}" "$2" "$3"; }
sha_ok() { [[ $(sha256sum "$1" | cut -d' ' -f1) == "$2" ]]; }
pins=$(declare -p METAMATH_EXE_REPO METAMATH_EXE_COMMIT CHECKMM_REPO CHECKMM_COMMIT CHECKMM_SHA256 \
  MMVERIFY_REPO MMVERIFY_COMMIT MMVERIFY_SHA256)

# the sha256 of the two binaries, as recorded when this script built them: the record must list exactly
# metamath and checkmm, in that order (as written below), before `sha256sum --check` is trusted, since it
# checks only the files a record lists
built_ok() {
  local lines=() line
  [[ -f $dir/built.sha256 ]] || return 1
  while IFS= read -r line; do lines+=("$line"); done < "$dir/built.sha256"
  (( ${#lines[@]} == 2 )) && [[ ${lines[0]} =~ ^[0-9a-f]{64}\ \ metamath$ && ${lines[1]} =~ ^[0-9a-f]{64}\ \ checkmm$ ]] &&
    (cd "$dir" && sha256sum --check --status built.sha256)
}

if [[ -f $dir/pins.txt && $(<"$dir/pins.txt") == "$pins" && -x $dir/metamath && -x $dir/checkmm ]] &&
  sha_ok "$dir/src/checkmm.cpp" "$CHECKMM_SHA256" && sha_ok "$dir/mmverify.py" "$MMVERIFY_SHA256" && built_ok; then
  log "reusing the build in $dir (the same pins; the fetched files and the binaries as recorded)"
else
  rm -f "$dir/pins.txt" "$dir/built.sha256"
  # metamath-exe: one commit, fetched by its full sha (GitHub serves a commit by full sha only), checked out
  # clean: tracked files as committed, untracked and ignored files removed, so that only its sources build
  src=$dir/src/metamath-exe
  [[ -d $src/.git ]] || git init -q "$src" || die "git init $src"
  git -C "$src" fetch -q --depth 1 "$METAMATH_EXE_REPO" "$METAMATH_EXE_COMMIT" || die "cannot fetch metamath-exe $METAMATH_EXE_COMMIT"
  git -C "$src" checkout -q --force --detach FETCH_HEAD || die "cannot check out metamath-exe"
  git -C "$src" clean -q -f -d -x || die "cannot clean $src"
  [[ $(git -C "$src" rev-parse HEAD) == "$METAMATH_EXE_COMMIT" ]] || die "metamath-exe is not at $METAMATH_EXE_COMMIT"
  [[ -z $(git -C "$src" status --porcelain --ignored) ]] || die "$src is not a clean checkout of $METAMATH_EXE_COMMIT"
  log "metamath-exe at $METAMATH_EXE_COMMIT: gcc m*.c"
  (cd "$src/src" && gcc -O2 m*.c -o "$dir/metamath") || die "metamath.exe did not build"

  curl -sSfL -o "$dir/src/checkmm.cpp" "$(raw "$CHECKMM_REPO" "$CHECKMM_COMMIT" checkmm.cpp)" ||
    die "cannot fetch checkmm.cpp at $CHECKMM_COMMIT"
  sha_ok "$dir/src/checkmm.cpp" "$CHECKMM_SHA256" || die "checkmm.cpp: sha256 is not $CHECKMM_SHA256"
  log "checkmm.cpp at $CHECKMM_COMMIT: g++"
  g++ -O2 -o "$dir/checkmm" "$dir/src/checkmm.cpp" || die "checkmm did not build"

  curl -sSfL -o "$dir/mmverify.py" "$(raw "$MMVERIFY_REPO" "$MMVERIFY_COMMIT" mmverify.py)" ||
    die "cannot fetch mmverify.py at $MMVERIFY_COMMIT"
  sha_ok "$dir/mmverify.py" "$MMVERIFY_SHA256" || die "mmverify.py: sha256 is not $MMVERIFY_SHA256"
  log "mmverify.py at $MMVERIFY_COMMIT"
  (cd "$dir" && sha256sum metamath checkmm > built.sha256) || die "cannot record the sha256 of the binaries"
  printf '%s\n' "$pins" > "$dir/pins.txt"
fi

# (one argument would be read as a database to load, so the command comes on stdin)
banner=$(printf 'exit\n' | "$dir/metamath" 2>&1 | grep -m1 'Metamath - Version')
[[ -n $banner ]] || die "$dir/metamath does not print a Metamath banner"
log "${banner%%Type HELP*}"
printf 'PM_MM_METAMATH=%s\nPM_MM_CHECKMM=%s\nPM_MM_MMVERIFY=%s\n' "$dir/metamath" "$dir/checkmm" "$dir/mmverify.py"
