import Lake
open Lake DSL

package «AbundantFactoring» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «AbundantFactoring» where
  roots := #[`AbundantFactoring]
