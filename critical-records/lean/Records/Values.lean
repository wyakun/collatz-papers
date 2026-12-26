module

public import Records.ExactPath
public import Records.Certificates

/-! All quoted table entries as equalities in the real Bellman table. Every numerical computation in the certificates reduces in the Lean kernel. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Examples

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

theorem H10_461551 : table 10 461551 = 298829/131072 := by
  apply le_antisymm
  · exact upper (p := 298829) (q := 131072) (by decide) (by decide) (by decide +kernel)
  · exact (exact_path 1024507 461551 10 59049 298829 131072
      [1,2,1,2,1,4,2,1,1,2] (by decide +kernel)).le_table (by decide)

theorem H11_461551 : table 11 461551 = 1254365/524288 := by
  apply le_antisymm
  · exact upper (p := 1254365) (q := 524288) (by decide) (by decide) (by decide +kernel)
  · exact (exact_path 1366009 461551 11 177147 1254365 524288
      [2,1,2,1,2,1,4,2,1,1,2] (by decide +kernel)).le_table (by decide)

theorem H11_692327 : table 11 692327 = 1027559/262144 := by
  apply le_antisymm
  · exact upper (p := 1027559) (q := 262144) (by decide) (by decide) (by decide +kernel)
  · exact (exact_path 1024507 692327 11 177147 1027559 262144
      [1,2,1,2,1,4,2,1,1,2,1] (by decide +kernel)).le_table (by decide)

theorem H12_692327 : table 12 692327 = 602353/131072 := by
  apply le_antisymm
  · exact upper (p := 602353) (q := 131072) (by decide) (by decide) (by decide +kernel)
  · exact (exact_path 170751 692327 12 531441 602353 131072
      [1,1,1,1,1,1,1,2,3,1,1,3] (by decide +kernel)).le_table (by decide)

theorem H6_581 : table 6 581 = 809/1024 := by
  apply le_antisymm
  · exact upper (p := 809) (q := 1024) (by decide) (by decide) (by decide +kernel)
  · exact (exact_path 815 581 6 729 809 1024
      [1,1,1,2,2,3] (by decide +kernel)).le_table (by decide)

theorem H7_581 : table 7 581 = 2347/2048 := by
  apply le_antisymm
  · exact upper (p := 2347) (q := 2048) (by decide) (by decide) (by decide +kernel)
  · exact (exact_path 543 581 7 2187 2347 2048
      [1,1,1,1,2,2,3] (by decide +kernel)).le_table (by decide)

theorem H9_92495 : table 9 92495 = 2471/1024 := by
  apply le_antisymm
  · exact upper (p := 2471) (q := 1024) (by decide) (by decide) (by decide +kernel)
  · exact (exact_path 129921 92495 6 729 2471 1024
      [2,2,2,1,2,1] (by decide +kernel)).le_table (by decide)

theorem H2_29 : table 2 29 = 7/8 := by
  apply le_antisymm
  · exact upper (p := 7) (q := 8) (by decide) (by decide) (by decide +kernel)
  · exact (exact_path 25 29 2 9 7 8
      [2,1] (by decide +kernel)).le_table (by decide)

theorem H3_29 : table 3 29 = 37/32 := by
  apply le_antisymm
  · exact upper (p := 37) (q := 32) (by decide) (by decide) (by decide +kernel)
  · exact (exact_path 33 29 3 27 37 32
      [2,2,1] (by decide +kernel)).le_table (by decide)

end Examples

end
end Collatz.B2
