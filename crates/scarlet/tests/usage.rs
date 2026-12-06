//! What `scarlet` says to a command that it does not have.

use std::process::Command;

fn refused(command: &str) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_scarlet"))
        .arg(command)
        .output()
        .expect("run scarlet");
    assert_eq!(out.status.code(), Some(2), "{command}");
    String::from_utf8_lossy(&out.stderr).into_owned()
}

#[test]
fn update_points_to_upgrade() {
    let said = refused("update");
    assert!(
        said.contains("run scarlet upgrade to get the newest version"),
        "{said}"
    );
    assert!(!said.contains("--help"), "{said}");
}

#[test]
fn another_wrong_command_points_to_help() {
    let said = refused("nonsense");
    assert!(said.contains("run scarlet --help for usage"), "{said}");
}
