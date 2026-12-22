# Upgrading Lean and Mathlib in QICLean and TNLean

TNLean requires QICLean, and Lake builds both against TNLean's Mathlib. If the two repositories
pin different toolchains or Mathlib revisions, nothing reports a conflict: QICLean modules fail
to elaborate inside a TNLean build. So QICLean moves first, and TNLean follows in one pull
request. No CI step checks this.

## Procedure

1. **QICLean.** Dispatch `update.yml`, which opens the pull request that moves the toolchain,
   Mathlib and the manifest, or make it by hand. Repair the proofs, run
   `gh workflow run nightly.yml --ref <branch>`, and merge once it passes.
2. **QICLean.** Push a tag `vX.Y.Z` on the merged commit. `release-archive.yml` publishes the
   compiled library for that tag. (`create-release.yml` adds the toolchain tag by itself.)
3. **TNLean**, in one pull request: copy `lean-toolchain`; set `rev` of `qiclean` to the tagged
   commit or the tag, and `rev` of `mathlib` to QICLean's; run `lake update qiclean mathlib` in
   the root and in `docbuild/`; build, and repair the proofs.

A QICLean change that leaves the toolchain and Mathlib alone needs only the new `qiclean`
revision in TNLean.

## The release archive

Lake downloads the archive instead of compiling QICLean when the pinned commit carries a tag
with an archive for the platform and `.lake/packages/qiclean/.lake/build` does not exist yet
(`preferReleaseBuild` in `lakefile.toml`). CI publishes the Linux archive only; on macOS QICLean
is compiled. A pin at an untagged commit compiles QICLean everywhere, and only TNLean's nightly
cache then keeps the result.
