import Submission.Regular
import Submission.FromBundle

/-!
# The recursive upper bound

If the old degree exponent is `d`, stretching to paths of length `l+1` and
anchoring realizes the degree exponent `e = 1/(l+2-d)`. Indeed, in an
almost-regular graph the bundle bound and the upper bound on its auxiliary
graph give `D^(l+3) ≤ const * n * D^(1+d)`.
-/

namespace Erdos571
open SimpleGraph Finset Function
open scoped Classical
noncomputable section

private lemma exponent_step (l : ℕ) {D n E A C d e : ℝ}
    (hD : 0 < D) (hn : 0 ≤ n) (hA : 0 < A) (hC : 0 < C)
    (he : 0 < e) (heq : ((l:ℝ) + 2 - d) * e = 1)
    (hpack : D ^ (l+3) ≤ A * n * E) (hcount : E ≤ C * (2*D) ^ (1+d)) :
    D ≤ (A * C * 2 ^ (1+d)) ^ e * n ^ e := by
  have h : D ^ ((l:ℝ)+2-d) ≤ (A*C*2^(1+d)) * n := by
    rw [show (l:ℝ)+2-d = ((l+3 : ℕ):ℝ) - (1+d) by push_cast; ring,
      Real.rpow_sub hD, Real.rpow_natCast,div_le_iff₀ (by positivity)]
    refine (hpack.trans (mul_le_mul_of_nonneg_left hcount (by positivity))).trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hD.le]
    ring
  have hh := Real.rpow_le_rpow (by positivity) h he.le
  rwa [← Real.rpow_mul hD.le,heq,Real.rpow_one,Real.mul_rpow (by positivity) hn] at hh

namespace Tile

theorem Upper.stretch {P : Tile} {d e : ℝ} (h : P.Upper d) (hd : 0 ≤ d)
    (l : ℕ) (he : 0 < e) (he' : e < 1) (heq : ((l:ℝ)+2-d) * e = 1) :
    (P.stretch l).Upper e := by
  intro p hp
  obtain ⟨C,hC,hcount⟩ := h p hp
  refine regularize he he' _ ((P.stretch l).hered p) ?_
  intro M hM
  obtain ⟨A,D₀,hA,pack⟩ := pack_paths (budget P p (l+1)) (l+1)
    (Fintype.card (P.Vert p)) M (by omega) hM
  let K := ((A:ℝ)*C*2^(1+d))^e
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K + (D₀+1:ℕ),by positivity,?_⟩
  intro V _ G D hfree hn hD havg
  by_cases hlarge : D₀+1 ≤ D
  · obtain ⟨a,b,s,r,hpack⟩ := pack G D hn (by omega) hD havg (fun hg => hfree hg.copy)
    have ha := hcount (r.aux (Nat.succ_pos _)) (fun ho => hfree (r.copy hp ho))
    have haux : (#s : ℝ) ≤ C * (2*(D:ℝ))^(1+d) := by
      have hsize : (Fintype.card (Bundle.hubs (l+1) s) : ℝ) ≤ 2 * D := by
        exact_mod_cast r.card_hubs D hD
      calc
        _ ≤ (ec (r.aux (Nat.succ_pos _)) : ℝ) := by exact_mod_cast r.card_aux (Nat.succ_pos _)
        _ ≤ _ := ha.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hsize (by positivity)) hC.le)
    have hpos : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
    have bound : (D : ℝ) ≤ K * (Fintype.card V : ℝ) ^ e :=
      exponent_step l hpos (by positivity) (by exact_mod_cast hA) hC he heq
        (by exact_mod_cast hpack) haux
    exact bound.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity))
  · calc
      (D:ℝ) ≤ ((D₀+1:ℕ):ℝ) := by exact_mod_cast le_of_not_ge hlarge
      _ ≤ K + (D₀+1:ℕ) := le_add_of_nonneg_left hK.le
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow (by exact_mod_cast hn) he.le)

/-- The initial tile. Its powers are stars. -/
def seed : Tile where
  R := Unit
  F := Unit
  E := Unit
  root := ()
  u _ := .inl ()
  v _ := .inr ()
  side := Sum.elim (fun _ => false) (fun _ => true)
  cross _ := by decide
  free _ := ⟨(), .inr rfl⟩
  uniq _ _ _ := Subsingleton.elim ..
  rigid c hc := by
    rintro (⟨⟩|⟨⟩) (⟨⟩|⟨⟩)
    · rfl
    · exact hc ()
    · exact (hc ()).symm
    · rfl

lemma seed_a : seed.a = 1 := Fintype.card_unit
lemma seed_b : seed.b = 1 := Fintype.card_unit

lemma seed_occurs {V : Type} [Fintype V] {G : SimpleGraph V} {p : ℕ} (x : V)
    (h : p ≤ #(ng G x)) : seed.Occurs p G := by
  obtain ⟨g⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin p) ≤ Fintype.card (ng G x) by rwa [Fintype.card_fin,Fintype.card_coe])
  let f : seed.Vert p → V := Sum.elim (fun _ => x) (fun z => (g z.2).val)
  have hg (i : Fin p) : G.Adj x (g i).val := (mem_ng ..).mp (g i).property
  refine ⟨f,?_,fun e => hg e.2⟩
  rintro (⟨⟩|⟨⟨⟩,i⟩) (⟨⟩|⟨⟨⟩,j⟩) he
  · rfl
  · exact ((hg j).ne he).elim
  · exact ((hg i).ne he.symm).elim
  · have hij := g.injective (show g i = g j from Subtype.ext he)
    rw [hij]

theorem seed_upper : seed.Upper 0 := by
  intro p hp
  refine ⟨p,by positivity,?_⟩
  intro V _ G hfree
  have hbound : ec G ≤ Fintype.card V * p := by
    rw [ec,← card_univ]
    refine sum_cap ?_
    intro x _
    exact le_of_not_gt (fun h => hfree (seed_occurs x h.le))
  rw [add_zero, Real.rpow_one, mul_comm]
  exact_mod_cast hbound

end Tile
end
end Erdos571
