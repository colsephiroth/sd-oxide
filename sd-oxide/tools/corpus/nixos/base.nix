# SPDX-License-Identifier: LGPL-2.1-or-later
{ ... }: {
  fileSystems."/" = { device = "/dev/sda1"; fsType = "ext4"; };
  boot.loader.grub.device = "nodev";
  system.stateVersion = "26.11";
  documentation.enable = false;
}
