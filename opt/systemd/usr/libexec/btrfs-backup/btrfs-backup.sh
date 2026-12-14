#!/bin/bash

# Copyright (C) 2026 Daniel Mueller <deso@posteo.net>
# SPDX-License-Identifier: GPL-3.0-or-later

main() {
  if [[ $# -lt 1 ]]; then
    echo >&2 "Usage: ${0##*/} <config-file>"
    return 1
  fi

  local config="${1}"
  shift

  # Load configuration (including Bash arrays).
  source "${config}" || {
    echo >&2 "failed to load configuration '${config}'"
    return 1
  }

  if [[ -z "${BTRFS_BACKUP_SRCREPO}" ||
        -z "${BTRFS_BACKUP_DSTREPO}" ]] ||
     (( ${#BTRFS_BACKUP_SUBVOLS[@]} == 0 )); then
    cat >&2 <<EOF
The following variables are required:
BTRFS_BACKUP_SRCREPO: The source repository, i.e., the directory
                      where snapshots are stored.
BTRFS_BACKUP_DSTREPO: The destination repository.
BTRFS_BACKUP_SUBVOLS: A list (array) of subvolumes to backup.

Optionally, the following variables are honored:
BTRFS_BACKUP_DSTCOMMAND: The command to reach the destination system.
BTRFS_BACKUP_TAG:        The tag to use for snapshots.
BTRFS_BACKUP_KEEP_FOR:   String describing how long to keep snapshots
                         (e.g., 1m = one month)
EOF
    return 1
  fi

  # BTRFS_BACKUP_PROG is optional.
  local -r btrfs_backup="${BTRFS_BACKUP_PROG:-/usr/bin/btrfs-backup}"
  # BTRFS_BACKUP_DSTCOMMAND is optional.
  local -r dstcmd="${BTRFS_BACKUP_DSTCOMMAND:-}"
  # BTRFS_BACKUP_TAG is optional.
  local -r tag="${BTRFS_BACKUP_TAG:-}"
  local -r src="${BTRFS_BACKUP_SRCREPO}"
  local -r dst="${BTRFS_BACKUP_DSTREPO}"

  local -a args=()
  local -a backup_args=()

  args=("${BTRFS_BACKUP_SUBVOLS[@]}"
        --source "${src}"
        --destination "${dst}")

  if [[ -n "${dstcmd}" ]]; then
    args+=(--remote-command "${dstcmd}")
  fi

  backup_args=(backup "--tag=${tag}" "${args[@]}")

  "${btrfs_backup}" "${backup_args[@]}" || return

  local keep_snapshots_for="${BTRFS_BACKUP_KEEP_FOR:-}"
  if [[ -n "${keep_snapshots_for}" ]]; then
    local -a purge_args=(
      purge
      "--tag=${tag}"
      "--keep-for=${keep_snapshots_for}"
      "${args[@]}"
    )

    "${btrfs_backup}" "${purge_args[@]}" || return
  fi

  return 0
}

main "$@"
