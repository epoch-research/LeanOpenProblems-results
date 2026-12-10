import Submission.HubReservoir
import Submission.HubHeavyPeel

/-! Abundant admissible heavy paths force a two-hub reservoir. The density
loss for distinct common rows is fixed before selecting the heavy threshold. -/
namespace Hub
open Finset Heavy

/-- Uniform heavy-path bound in the absence of a reservoir. This producer
requires only a maximum degree and does not use a placement theorem. -/
theorem heavy_sparse_reservoir {I E : Type} [Fintype I] [Fintype E] (D : Diagram I E)
    (m j L C : ℕ) (hj : 2 ≤ j) (hjm : j ≤ m+1) :
    ∃ M Δ₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
    Δ₀ ≤ Δ → (∀ v, G.degree v ≤ Δ) → G.IsBipartite →
    ¬ Nonempty (Reservoir G D m j) → ∀ F : Family V, Valid F G → Hered F → Bounded F j L →
    C * (bad F j M).card ≤ Fintype.card V * Δ^j := by
  classical
  cases j with
  | zero => omega
  | succ n =>
    have hn : 0 < n := by omega
    let r := Fintype.card {i : I // D.side i = false} + 1
    let K := (C+1)*(L+1)
    let T := columnLoss K r
    let R := reserve D m
    let M₁ := 2*T*(R+(r+1)+1)*L
    let M₂ := (m+2)*R*(L*L)
    let M := max M₁ M₂
    refine ⟨M,4*K*(r+1),?_⟩
    intro V _ G _ Δ hΔ hdeg hbip hno F hv hh hb
    by_contra! hlarge
    apply hno
    obtain ⟨w,hw⟩ := abundant_pinned G hv hh hn hb hlarge
    obtain ⟨S,hS,Z,hZ,hsize,hcols⟩ := dense_stars (G.neighborFinset w) (reach G n w)
      (partners G F (n+1) M w) K r Δ (Δ^n) (by dsimp [K]; positivity) hΔ
      (by simpa using hdeg w) (card_reach G hdeg n w) (fun _ _ => filter_subset ..) hw
    obtain ⟨hSX,hSc⟩ := mem_powersetCard.mp hS
    let e : Option {i : I // D.side i = false} ≃ ↥S := Fintype.equivOfCardEq (by
      rw [Fintype.card_option,Fintype.card_coe,hSc])
    let x := (e none).val
    let rows : {i : I // D.side i = false} ↪ V :=
      Function.Embedding.some.trans (e.toEmbedding.trans (Function.Embedding.subtype _))
    have xs : x ∈ S := (e none).property
    have rs (i) : rows i ∈ S := (e (some i)).property
    have spoke {a} (ha : a ∈ S) := (G.mem_neighborFinset w a).mp (hSX ha)
    have rich {a z} (ha : a ∈ S) (hz : z ∈ Z) := ((mem_partners G).mp (hcols z hz ha)).2
    let B := insert w S
    have hB : B.card ≤ r+1 := (card_insert_le ..).trans (by rw [hSc])
    have hM : 2*T*(R+B.card+1)*L ≤ M := calc
      _ ≤ 2*T*(R+(r+1)+1)*L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left _ (by omega))
      _ ≤ M := le_max_left M₁ M₂
    obtain ⟨U,hU,W,hW,hUn,hWn,hdis,du,dz⟩ := peel_spare G hv hh hn hb hdeg hbip x w
      (spoke xs) Z B hZ hsize (fun _ hz => rich xs hz) hM
    refine ⟨{ anchor := w, rows := rows, spokes := fun i => spoke (rs i),
              U := U, Z := W, U_nonempty := hUn, Z_nonempty := hWn, disj := hdis,
              away := ?_, minU := ?_, minZ := ?_, rich := ?_ }⟩
    · intro a ha
      have hout : a ∉ B := by
        rcases mem_union.mp ha with h | h
        · exact (mem_sdiff.mp (hU h)).2
        · exact (mem_sdiff.mp (hW h)).2
      exact ⟨fun he => hout (he ▸ mem_insert_self ..),
        fun i he => hout (he ▸ mem_insert_of_mem (rs i))⟩
    · intro u hu
      convert du u hu using 1
      congr 2
    · intro z hz
      convert dz z hz using 1
      congr 2
    · intro i z hz B' hB'
      apply link_of_large_fiber hv hh hb B'
      calc
        _ ≤ M₂ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.succ_le_succ hjm) hB')
        _ ≤ M := le_max_right M₁ M₂
        _ < _ := rich (rs i) (mem_sdiff.mp (hW hz)).1

end Hub
