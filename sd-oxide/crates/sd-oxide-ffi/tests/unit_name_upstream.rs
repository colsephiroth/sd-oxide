// SPDX-License-Identifier: LGPL-2.1-or-later
//! The tests of systemd v263's `src/test/test-unit-name.c` for the
//! functions this crate provides, converted mechanically: the statements
//! of 13 TEST() bodies, 169 cases. The helpers they call are in
//! `common/mod.rs`. Regenerate with tools/convert-unit-name-test.py. Do not
//! edit by hand.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::panic)]

mod common;
use common::*;

#[rustfmt::skip]
#[test]
fn upstream_unit_name_tests() {
    // TEST(unit_name_is_valid)
    test_unit_name_is_valid_one(S(b"foo.service"), ANY, true);
    test_unit_name_is_valid_one(S(b"foo.service"), PLAIN, true);
    test_unit_name_is_valid_one(S(b"foo.service"), INSTANCE, false);
    test_unit_name_is_valid_one(S(b"foo.service"), TEMPLATE, false);
    test_unit_name_is_valid_one(S(b"foo.service"), INSTANCE | TEMPLATE, false);
    test_unit_name_is_valid_one(S(b"foo@bar.service"), ANY, true);
    test_unit_name_is_valid_one(S(b"foo@bar.service"), PLAIN, false);
    test_unit_name_is_valid_one(S(b"foo@bar.service"), INSTANCE, true);
    test_unit_name_is_valid_one(S(b"foo@bar.service"), TEMPLATE, false);
    test_unit_name_is_valid_one(S(b"foo@bar.service"), INSTANCE | TEMPLATE, true);
    test_unit_name_is_valid_one(S(b"foo@bar@bar.service"), ANY, true);
    test_unit_name_is_valid_one(S(b"foo@bar@bar.service"), PLAIN, false);
    test_unit_name_is_valid_one(S(b"foo@bar@bar.service"), INSTANCE, true);
    test_unit_name_is_valid_one(S(b"foo@bar@bar.service"), TEMPLATE, false);
    test_unit_name_is_valid_one(S(b"foo@bar@bar.service"), INSTANCE | TEMPLATE, true);
    test_unit_name_is_valid_one(S(b"foo@.service"), ANY, true);
    test_unit_name_is_valid_one(S(b"foo@.service"), PLAIN, false);
    test_unit_name_is_valid_one(S(b"foo@.service"), INSTANCE, false);
    test_unit_name_is_valid_one(S(b"foo@.service"), TEMPLATE, true);
    test_unit_name_is_valid_one(S(b"foo@.service"), INSTANCE | TEMPLATE, true);
    test_unit_name_is_valid_one(S(b".test.service"), PLAIN, true);
    test_unit_name_is_valid_one(S(b".test@.service"), TEMPLATE, true);
    test_unit_name_is_valid_one(S(b"_strange::::.service"), ANY, true);
    test_unit_name_is_valid_one(S(b".service"), ANY, false);
    test_unit_name_is_valid_one(S(b""), ANY, false);
    test_unit_name_is_valid_one(S(b"foo.waldo"), ANY, false);
    test_unit_name_is_valid_one(S(b"@.service"), ANY, false);
    test_unit_name_is_valid_one(S(b"@piep.service"), ANY, false);
    test_unit_name_is_valid_one(S(b"user@1000.slice"), ANY, true);
    test_unit_name_is_valid_one(S(b"user@1000.slice"), INSTANCE, true);
    test_unit_name_is_valid_one(S(b"user@1000.slice"), TEMPLATE, false);
    test_unit_name_is_valid_one(S(b"foo@%i.service"), ANY, false);
    test_unit_name_is_valid_one(S(b"foo@%i.service"), INSTANCE, false);
    test_unit_name_is_valid_one(S(b"foo@%%i.service"), INSTANCE, false);
    test_unit_name_is_valid_one(S(b"foo@%%i%f.service"), INSTANCE, false);
    test_unit_name_is_valid_one(S(b"foo@%F.service"), INSTANCE, false);
    test_unit_name_is_valid_one(S(b"foo.target.wants/plain.service"), ANY, false);
    test_unit_name_is_valid_one(S(b"foo.target.conf/foo.conf"), ANY, false);
    test_unit_name_is_valid_one(S(b"foo.target.requires/plain.socket"), ANY, false);
    // TEST(unit_name_replace_instance)
    test_unit_name_replace_instance_one(S(b"foo@.service"), S(b"waldo"), S(b"foo@waldo.service"), 0);
    test_unit_name_replace_instance_one(S(b"foo@xyz.service"), S(b"waldo"), S(b"foo@waldo.service"), 0);
    test_unit_name_replace_instance_one(S(b"xyz"), S(b"waldo"), None, -EINVAL);
    test_unit_name_replace_instance_one(S(b""), S(b"waldo"), None, -EINVAL);
    test_unit_name_replace_instance_one(S(b"foo.service"), S(b"waldo"), None, -EINVAL);
    test_unit_name_replace_instance_one(S(b".service"), S(b"waldo"), None, -EINVAL);
    test_unit_name_replace_instance_one(S(b"foo@"), S(b"waldo"), None, -EINVAL);
    test_unit_name_replace_instance_one(S(b"@bar"), S(b"waldo"), None, -EINVAL);
    // TEST(unit_name_is_hashed)
    assert!(!unit_name_is_hashed(S(b"")));
    assert!(!unit_name_is_hashed(S(b"foo@bar.service")));
    assert!(!unit_name_is_hashed(S(b"foo@.service")));
    assert!(unit_name_is_hashed(S(b"waldoaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa_7736d9ed33c2ec55.mount")));
    assert!(!unit_name_is_hashed(S(b"waldoaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa_7736D9ED33C2EC55.mount")));
    assert!(!unit_name_is_hashed(S(b"waldoaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa!7736d9ed33c2ec55.mount")));
    assert!(!unit_name_is_hashed(S(b"waldoaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa_7736d9gd33c2ec55.mount")));
    assert!(!unit_name_is_hashed(S(b"waldoaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa_.mount")));
    assert!(!unit_name_is_hashed(S(b"waldoaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa_2103e1466b87f7f7@waldo.mount")));
    assert!(!unit_name_is_hashed(S(b"waldoaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa_2103e1466b87f7f7@.mount")));
    // TEST(unit_name_from_path_instance)
    test_unit_name_from_path_instance_one(S(b"waldo"), S(b"/waldo"), S(b".mount"), S(b"waldo@waldo.mount"), 0);
    test_unit_name_from_path_instance_one(S(b"waldo"), S(b"/waldo////quuix////"), S(b".mount"), S(b"waldo@waldo-quuix.mount"), 0);
    test_unit_name_from_path_instance_one(S(b"waldo"), S(b"/"), S(b".mount"), S(b"waldo@-.mount"), 0);
    test_unit_name_from_path_instance_one(S(b"waldo"), S(b""), S(b".mount"), S(b"waldo@-.mount"), 0);
    test_unit_name_from_path_instance_one(S(b"waldo"), S(b"///"), S(b".mount"), S(b"waldo@-.mount"), 0);
    test_unit_name_from_path_instance_one(S(b"waldo"), S(b".."), S(b".mount"), None, -EINVAL);
    test_unit_name_from_path_instance_one(S(b"waldo"), S(b"/foo"), S(b".waldi"), None, -EINVAL);
    test_unit_name_from_path_instance_one(S(b"wa--ldo"), S(b"/--"), S(b".mount"), S(b"wa--ldo@\\x2d\\x2d.mount"), 0);
    // TEST(unit_name_to_path)
    test_unit_name_to_path_one(S(b"home.mount"), S(b"/home"), 0);
    test_unit_name_to_path_one(S(b"home-lennart.mount"), S(b"/home/lennart"), 0);
    test_unit_name_to_path_one(S(b"home-lennart-.mount"), None, -EINVAL);
    test_unit_name_to_path_one(S(b"-home-lennart.mount"), None, -EINVAL);
    test_unit_name_to_path_one(S(b"-home--lennart.mount"), None, -EINVAL);
    test_unit_name_to_path_one(S(b"home-..-lennart.mount"), None, -EINVAL);
    test_unit_name_to_path_one(S(b""), None, -EINVAL);
    test_unit_name_to_path_one(S(b"home/foo"), None, -EINVAL);
    // TEST(unit_instance_is_valid)
    assert!(unit_instance_is_valid(S(b"fooBar")));
    assert!(unit_instance_is_valid(S(b"foo-bar")));
    assert!(unit_instance_is_valid(S(b"foo.stUff")));
    assert!(unit_instance_is_valid(S(b"fOo123.stuff")));
    assert!(unit_instance_is_valid(S(b"@f_oo123.Stuff")));
    assert!(!unit_instance_is_valid(S(b"$\xc2\xa2\xc2\xa3")));
    assert!(!unit_instance_is_valid(S(b"")));
    assert!(!unit_instance_is_valid(S(b"foo bar")));
    assert!(!unit_instance_is_valid(S(b"foo/bar")));
    // TEST(unit_prefix_is_valid)
    assert!(unit_prefix_is_valid(S(b"fooBar")));
    assert!(unit_prefix_is_valid(S(b"foo-bar")));
    assert!(unit_prefix_is_valid(S(b"foo.stUff")));
    assert!(unit_prefix_is_valid(S(b"fOo123.stuff")));
    assert!(unit_prefix_is_valid(S(b"foo123.Stuff")));
    assert!(!unit_prefix_is_valid(S(b"$\xc2\xa2\xc2\xa3")));
    assert!(!unit_prefix_is_valid(S(b"")));
    assert!(!unit_prefix_is_valid(S(b"foo bar")));
    assert!(!unit_prefix_is_valid(S(b"foo/bar")));
    assert!(!unit_prefix_is_valid(S(b"@foo-bar")));
    // TEST(slice_name_is_valid)
    assert!(slice_name_is_valid(S(b"-.slice")));
    assert!(slice_name_is_valid(S(b"foo.slice")));
    assert!(slice_name_is_valid(S(b"foo-bar.slice")));
    assert!(slice_name_is_valid(S(b"foo-bar-baz.slice")));
    assert!(!slice_name_is_valid(S(b"-foo-bar-baz.slice")));
    assert!(!slice_name_is_valid(S(b"foo-bar-baz-.slice")));
    assert!(!slice_name_is_valid(S(b"-foo-bar-baz-.slice")));
    assert!(!slice_name_is_valid(S(b"foo-bar--baz.slice")));
    assert!(!slice_name_is_valid(S(b"foo--bar--baz.slice")));
    assert!(!slice_name_is_valid(S(b".slice")));
    assert!(!slice_name_is_valid(S(b"")));
    assert!(!slice_name_is_valid(S(b"foo.service")));
    assert!(!slice_name_is_valid(S(b"foo@.slice")));
    assert!(!slice_name_is_valid(S(b"foo@bar.slice")));
    assert!(!slice_name_is_valid(S(b"foo-bar@baz.slice")));
    assert!(!slice_name_is_valid(S(b"foo@bar@baz.slice")));
    assert!(!slice_name_is_valid(S(b"foo@bar-baz.slice")));
    assert!(!slice_name_is_valid(S(b"-foo-bar-baz@.slice")));
    assert!(!slice_name_is_valid(S(b"foo-bar-baz@-.slice")));
    assert!(!slice_name_is_valid(S(b"foo-bar-baz@a--b.slice")));
    assert!(!slice_name_is_valid(S(b"-foo-bar-baz@-.slice")));
    assert!(!slice_name_is_valid(S(b"foo-bar--baz@.slice")));
    assert!(!slice_name_is_valid(S(b"foo--bar--baz@.slice")));
    assert!(!slice_name_is_valid(S(b"@.slice")));
    assert!(!slice_name_is_valid(S(b"foo@bar.service")));
    // TEST(build_parent_slice)
    test_build_parent_slice_one(S(b"-.slice"), None, 0);
    test_build_parent_slice_one(S(b"foo.slice"), S(b"-.slice"), 1);
    test_build_parent_slice_one(S(b"foo-bar.slice"), S(b"foo.slice"), 1);
    test_build_parent_slice_one(S(b"foo-bar-baz.slice"), S(b"foo-bar.slice"), 1);
    test_build_parent_slice_one(S(b"foo-bar--baz.slice"), None, -EINVAL);
    test_build_parent_slice_one(S(b"-foo-bar.slice"), None, -EINVAL);
    test_build_parent_slice_one(S(b"foo-bar-.slice"), None, -EINVAL);
    test_build_parent_slice_one(S(b"foo-bar.service"), None, -EINVAL);
    test_build_parent_slice_one(S(b".slice"), None, -EINVAL);
    test_build_parent_slice_one(S(b"foo@bar.slice"), None, -EINVAL);
    test_build_parent_slice_one(S(b"foo-bar@baz.slice"), None, -EINVAL);
    test_build_parent_slice_one(S(b"foo-bar--@baz.slice"), None, -EINVAL);
    test_build_parent_slice_one(S(b"-foo-bar@bar.slice"), None, -EINVAL);
    test_build_parent_slice_one(S(b"foo-bar@-.slice"), None, -EINVAL);
    test_build_parent_slice_one(S(b"foo@bar.service"), None, -EINVAL);
    test_build_parent_slice_one(S(b"@.slice"), None, -EINVAL);
    // TEST(unit_name_template)
    test_u_n_t_one(S(b"foo@bar.service"), S(b"foo@.service"), 0);
    test_u_n_t_one(S(b"foo.mount"), None, -EINVAL);
    // TEST(unit_name_path_unescape)
    test_unit_name_path_unescape_one(S(b"foo"), S(b"/foo"), 0);
    test_unit_name_path_unescape_one(S(b"foo-bar"), S(b"/foo/bar"), 0);
    test_unit_name_path_unescape_one(S(b"foo-.bar"), S(b"/foo/.bar"), 0);
    test_unit_name_path_unescape_one(S(b"foo-bar-baz"), S(b"/foo/bar/baz"), 0);
    test_unit_name_path_unescape_one(S(b"foo-bar\\x2dbaz"), S(b"/foo/bar-baz"), 0);
    test_unit_name_path_unescape_one(S(b"-"), S(b"/"), 0);
    test_unit_name_path_unescape_one(S(b"--"), None, -EINVAL);
    test_unit_name_path_unescape_one(S(b"-foo-bar"), None, -EINVAL);
    test_unit_name_path_unescape_one(S(b"foo--bar"), None, -EINVAL);
    test_unit_name_path_unescape_one(S(b"foo-bar-"), None, -EINVAL);
    test_unit_name_path_unescape_one(S(b".-bar"), None, -EINVAL);
    test_unit_name_path_unescape_one(S(b"foo-.."), None, -EINVAL);
    test_unit_name_path_unescape_one(S(b""), None, -EINVAL);
    test_unit_name_path_unescape_one(S(b"foo-bar\\x00baz"), None, -EINVAL);
    // TEST(unit_name_to_prefix)
    test_unit_name_to_prefix_one(S(b"foobar.service"), 0, S(b"foobar"));
    test_unit_name_to_prefix_one(S(b""), -EINVAL, None);
    test_unit_name_to_prefix_one(S(b"foobar"), -EINVAL, None);
    test_unit_name_to_prefix_one(S(b".service"), -EINVAL, None);
    test_unit_name_to_prefix_one(S(b"quux.quux"), -EINVAL, None);
    test_unit_name_to_prefix_one(S(b"quux.mount"), 0, S(b"quux"));
    test_unit_name_to_prefix_one(S(b"quux-quux.mount"), 0, S(b"quux-quux"));
    test_unit_name_to_prefix_one(S(b"quux@bar.mount"), 0, S(b"quux"));
    test_unit_name_to_prefix_one(S(b"quux-@.mount"), 0, S(b"quux-"));
    test_unit_name_to_prefix_one(S(b"@.mount"), -EINVAL, None);
    // TEST(unit_name_prefix_equal)
    assert!(unit_name_prefix_equal(S(b"a.service"), S(b"a.service")));
    assert!(unit_name_prefix_equal(S(b"a.service"), S(b"a.mount")));
    assert!(unit_name_prefix_equal(S(b"a@b.service"), S(b"a.service")));
    assert!(unit_name_prefix_equal(S(b"a@b.service"), S(b"a@c.service")));
    assert!(!unit_name_prefix_equal(S(b"a.service"), S(b"b.service")));
    assert!(!unit_name_prefix_equal(S(b"a.service"), S(b"b.mount")));
    assert!(!unit_name_prefix_equal(S(b"a@a.service"), S(b"b.service")));
    assert!(!unit_name_prefix_equal(S(b"a@a.service"), S(b"b@a.service")));
    assert!(!unit_name_prefix_equal(S(b"a"), S(b"b")));
    assert!(!unit_name_prefix_equal(S(b"a"), S(b"a")));
}
