Systemd Setup
-------------

**btrfs-backup** performs backup of one or more subvolumes and leaves
scheduling and plumbing to the user. This directory describes an example
integration with the `systemd` service manager, which can be dropped
into place and adapted:

```
.
├── etc/
│   ├── conf.d/
│   │   └── btrfs-backup-usb
│   └── systemd/system/
│       └── btrfs-backup@.service
└── usr/libexec/btrfs-backup/btrfs-backup.sh
```

The setup consists of three layers:

- All backup specific state lives in a shell configuration file in
  `/etc/conf.d/btrfs-backup-<name>`, one per backup destination. In this
  example this is [`/etc/conf.d/btrfs-backup-usb`][btrfs-backup-usb].

- The helper script [`/usr/libexec/btrfs-backup/btrfs-backup.sh`][btrfs-backup.sh]
  sources one such configuration file, runs `btrfs-backup backup` on the
  configured subvolumes, and subsequently `btrfs-backup purge` if a
  retention period is configured.

- The template unit [`btrfs-backup@.service`][btrfs-backup@.service]
  runs the helper for one configuration file; the instance name is the
  file name in `/etc/conf.d`, so the example configuration above is run
  by `btrfs-backup@btrfs-backup-usb.service`.

When and how to run backups is left to the user: an ad hoc run is
started with `systemctl start btrfs-backup@btrfs-backup-usb.service`, a
timer or a udev rule takes care of unattended operation.

Reproducing the setup is just a matter of copying the pieces into place
and adapting the configuration file to your subvolumes, repositories,
and mount points:

```sh
# cp -a etc/. /etc/
# cp -a usr/. /usr/
# systemctl daemon-reload
```

The following variables are understood by the configuration files:

- `BTRFS_BACKUP_SRCREPO`: The source repository, i.e., the directory
  where snapshots are stored (required).
- `BTRFS_BACKUP_DSTREPO`: The destination repository (required).
- `BTRFS_BACKUP_SUBVOLS`: A list (array) of subvolumes to back up
  (required).
- `BTRFS_BACKUP_DSTCOMMAND`: A command to reach the destination system,
  e.g., `ssh server`, in which case the destination repository is a path
  on that remote system (optional; see the Remote Execution section in
  the main README).
- `BTRFS_BACKUP_TAG`: The tag to use for snapshots (optional; see the
  Snapshot Tagging section in the main README).
- `BTRFS_BACKUP_KEEP_FOR`: How long to keep snapshots, e.g., `1m` for
  one month; if set, a purge is run after each backup (optional).
- `BTRFS_BACKUP_PROG`: The `btrfs-backup` binary to invoke, defaulting
  to `/usr/bin/btrfs-backup` (optional).

The example files are deliberately minimal. A more advanced setup may
extend them with things such as grouping multiple destinations behind a
single target, mount dependencies via `RequiresMountsFor=` drop-ins,
destinations encrypted via `crypttab`, mounts pulled in on demand by
`automount` units, and failure reports (e.g., via email) via the
template unit's `OnFailure=` directive.

[btrfs-backup-usb]: etc/conf.d/btrfs-backup-usb
[btrfs-backup.sh]: usr/libexec/btrfs-backup/btrfs-backup.sh
[btrfs-backup@.service]: etc/systemd/system/btrfs-backup@.service
