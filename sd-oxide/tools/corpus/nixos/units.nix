# SPDX-License-Identifier: LGPL-2.1-or-later
# For each option path in `opts`, evaluate a NixOS system with that option
# set to true and return the text of every generated system and user unit,
# and the packages whose own unit files the system links in.
{ nixpkgs, optsJson }:
let
  opts = builtins.fromJSON optsJson;
  lib = import (nixpkgs + "/lib");
  try = v: let r = builtins.tryEval (builtins.deepSeq v v); in if r.success then r.value else null;
  eval = opt: import (nixpkgs + "/nixos/lib/eval-config.nix") {
    system = "x86_64-linux";
    modules = [ (import ./base.nix) ] ++ lib.optional (opt != "") (lib.setAttrByPath (lib.splitString "\t" opt) true);
  };
  units = us: lib.filter (x: x != null) (lib.mapAttrsToList (n: u: try (
    if u.enable or true then { name = n; text = builtins.unsafeDiscardStringContext u.text; } else null)) us);
  pkgs = ps: lib.filter (x: x != null) (map (p: try (builtins.unsafeDiscardStringContext "${p}")) ps);
  one = opt: let c = (eval opt).config; in {
    inherit opt;
    system = try (units c.systemd.units);
    user = try (units c.systemd.user.units);
    packages = try (pkgs (c.systemd.packages ++ [ c.systemd.package ]));
  };
in map one opts
