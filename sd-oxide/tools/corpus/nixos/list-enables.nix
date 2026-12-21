# SPDX-License-Identifier: LGPL-2.1-or-later
# List NixOS boolean `enable` options, as attribute paths.
{ nixpkgs }:
let
  lib = import (nixpkgs + "/lib");
  sys = import (nixpkgs + "/nixos/lib/eval-config.nix") {
    system = "x86_64-linux";
    modules = [ (import ./base.nix) ];
  };
  walk = path: v:
    if lib.isOption v then
      (if lib.last path == "enable" && (v.type.name or "") == "bool" then [ path ] else [ ])
    else if lib.isAttrs v && !(lib.isDerivation v) then
      lib.concatLists (lib.mapAttrsToList (n: c:
        let r = builtins.tryEval (walk (path ++ [ n ]) c); in if r.success then r.value else [ ]) v)
    else [ ];
in map (lib.concatStringsSep "\t") (walk [ ] sys.options)
