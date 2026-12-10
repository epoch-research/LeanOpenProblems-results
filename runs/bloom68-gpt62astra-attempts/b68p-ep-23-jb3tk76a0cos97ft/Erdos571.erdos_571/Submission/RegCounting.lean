import Submission.Host

/-! # Finite counting tools for almost-regularization

We count **ordered** edges between two finite vertex sets, which need not be disjoint.
Deleting one vertex from both sets in a square costs twice its degree. -/

namespace E571
open SimpleGraph Finset Fintype
noncomputable section

/-- Avoidance of a (not necessarily induced) copy pulls back along any graph copy. -/
theorem free_pullback {U V W : Type*} {F : SimpleGraph U} {H : SimpleGraph V}
    {G : SimpleGraph W} (h : F.Free G) (i : H ⊑ G) : F.Free H :=
  fun j => h (j.trans i)

namespace Reg
variable {V : Type*} (G : SimpleGraph V)

open scoped Classical in
def entry (x y : V) : ℝ := if G.Adj x y then 1 else 0

def row (t : Finset V) (x : V) : ℝ := ∑ y ∈ t, entry G x y

def mass (s t : Finset V) : ℝ := ∑ x ∈ s, row G t x

lemma entry_symm (x y : V) : entry G x y = entry G y x := by
  classical
  simp [entry, adj_comm]

lemma row_nonneg (t : Finset V) (x : V) : 0 ≤ row G t x := by
  exact sum_nonneg fun y _ => by simp [entry]; split <;> norm_num

lemma row_mono {t u : Finset V} (h : t ⊆ u) (x : V) : row G t x ≤ row G u x :=
  sum_le_sum_of_subset_of_nonneg h fun y _ _ => by unfold entry; split <;> norm_num

lemma mass_mono {s t u v : Finset V} (hs : s ⊆ u) (ht : t ⊆ v) : mass G s t ≤ mass G u v :=
  (sum_le_sum fun x (_ : x ∈ s) => row_mono G ht x).trans
    (sum_le_sum_of_subset_of_nonneg hs fun x _ _ => row_nonneg G v x)

lemma mass_symm (s t : Finset V) : mass G s t = mass G t s := by
  unfold mass row
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => entry_symm G x y

lemma mass_sdiff_loss [DecidableEq V] {s h : Finset V} (hs : h ⊆ s) :
    mass G s s ≤ mass G (s \ h) (s \ h) + 2 * mass G h s := by
  have split (t : Finset V) : mass G (s \ h) t + mass G h t = mass G s t := sum_sdiff hs
  have hle := mass_mono G (Subset.rfl (s := h)) (sdiff_subset : s \ h ⊆ s)
  linarith [split s, split (s \ h), mass_symm G s (s \ h)]

lemma mass_erase [DecidableEq V] {s : Finset V} {x : V} (hx : x ∈ s) :
    mass G (s.erase x) (s.erase x) + 2 * row G s x = mass G s s := by
  have h (t : Finset V) : mass G (s.erase x) t + row G t x = mass G s t :=
    sum_erase_add _ _ hx
  have hr := sum_erase_add s (entry G x) hx
  change row G (s.erase x) x + entry G x x = row G s x at hr
  simp [entry] at hr
  linarith [h s, h (s.erase x), mass_symm G s (s.erase x)]

lemma row_univ [Fintype V] [DecidableRel G.Adj] (x : V) : row G univ x = G.degree x := by
  simp only [row, entry, degree, neighborFinset_eq_filter, natCast_card_filter]
  apply Finset.sum_congr rfl; intro y _; by_cases h : G.Adj x y <;> simp [h]

lemma mass_univ [Fintype V] [DecidableRel G.Adj] :
    mass G univ univ = 2 * (#G.edgeFinset : ℝ) := by
  simpa [mass, row_univ, ← Nat.cast_sum] using
    (congrArg (Nat.cast : ℕ → ℝ) G.sum_degrees_eq_twice_card_edges)

open scoped Classical in
lemma row_induce (s : Finset V) (x : s) :
    row G s x = ((G.induce (s : Set V)).degree x : ℝ) := by
  rw [← row_univ]
  unfold row
  rw [univ_eq_attach s, ← sum_attach s (entry G x)]
  rfl

/-- Without replacement: some `k` entries have at least the original average.
If all entries exceed the target, any subset works; otherwise discard a cheap entry. -/
lemma sample (w : V → ℝ) (b : ℝ) (s : Finset V) (k : ℕ) (hk : k ≤ #s)
    (hb : b * #s ≤ ∑ x ∈ s, w x) :
    ∃ t ⊆ s, #t = k ∧ b * k ≤ ∑ x ∈ t, w x := by
  classical
  rcases eq_or_lt_of_le hk with he | hlt
  · exact ⟨s, Subset.rfl, he.symm, he ▸ hb⟩
  by_cases hall : ∀ x ∈ s, b ≤ w x
  · obtain ⟨t, ht, rfl⟩ := exists_subset_card_eq hk
    refine ⟨t, ht, rfl, ?_⟩
    simpa [nsmul_eq_mul, mul_comm] using t.card_nsmul_le_sum w b (fun x hx => hall x (ht hx))
  push Not at hall
  obtain ⟨x, hx, hw⟩ := hall
  have hc := card_erase_add_one hx
  have hc' : (#(s.erase x) : ℝ) + 1 = #s := by exact_mod_cast hc
  obtain ⟨t, ht, ht', hsum⟩ := sample w b (s.erase x) k (by omega) (by
    rw [← hc'] at hb
    linarith [sum_erase_add s w hx])
  exact ⟨t, ht.trans (erase_subset ..), ht', hsum⟩
termination_by #s
decreasing_by omega

def cut (c : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x ≠ c y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private lemma cut_sum_entry [Fintype V] [DecidableEq V] (x y : V) :
    2 * (∑ c : V → Bool, entry (cut G c) x y) = ∑ _c : V → Bool, entry G x y := by
  by_cases h : G.Adj x y
  · let e : (V → Bool) ≃ (V → Bool) :=
      Equiv.piCongrRight fun z => if z = x then Equiv.boolNot else Equiv.refl Bool
    have pair (c : V → Bool) : entry (cut G (e c)) x y + entry (cut G c) x y = entry G x y := by
      have hx : e c x = !(c x) := by simp [e, Equiv.piCongrRight_apply, Pi.map_apply]
      have hy : e c y = c y := by simp [e, Equiv.piCongrRight_apply, Pi.map_apply, h.ne.symm]
      simp only [entry, cut, h, true_and, if_true, hx, hy]
      cases c x <;> cases c y <;> norm_num
    rw [two_mul]
    conv_lhs => lhs; rw [← e.sum_comp (fun c => entry (cut G c) x y)]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun c _ => pair c
  · simp [entry, cut, h]

end Reg

open scoped Classical in
/-- Every finite graph has a spanning cut retaining at least half its edges. -/
theorem exists_large_bipartite {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ H : Host n, H.G ≤ G ∧ #G.edgeFinset ≤ 2 * #H.G.edgeFinset := by
  let weight (c : Fin n → Bool) := Reg.mass (Reg.cut G c) univ univ
  obtain ⟨c, _, hc⟩ := exists_max_image univ weight univ_nonempty
  have havg : ∑ _c : Fin n → Bool, Reg.mass G univ univ = ∑ f, 2 * weight f := by
    calc
      _ = ∑ x, ∑ y, ∑ _f : Fin n → Bool, Reg.entry G x y := by
        unfold Reg.mass Reg.row; rw [sum_comm]; apply Finset.sum_congr rfl; intro x _; rw [sum_comm]
      _ = ∑ x, ∑ y, ∑ f : Fin n → Bool, 2 * Reg.entry (Reg.cut G f) x y := by
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        rw [← mul_sum]
        exact (Reg.cut_sum_entry G x y).symm
      _ = _ := by
        simp only [weight, Reg.mass, Reg.row, mul_sum]; rw [sum_comm (s := (univ : Finset (Fin n → Bool)))]
        apply Finset.sum_congr rfl; intro x _; rw [sum_comm]
  have hsum := havg.le.trans (sum_le_sum (s := univ) fun f hf => mul_le_mul_of_nonneg_left (hc f hf) (by norm_num : (0:ℝ) ≤ 2))
  simp only [sum_const, nsmul_eq_mul] at hsum
  have hw := (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < #(univ : Finset (Fin n → Bool)))).mp hsum
  dsimp [weight] at hw
  rw [Reg.mass_univ, Reg.mass_univ] at hw
  refine ⟨⟨Reg.cut G c, c, fun h => h.2⟩, fun _ _ h => h.1, ?_⟩
  change #G.edgeFinset ≤ 2 * #(Reg.cut G c).edgeFinset
  exact_mod_cast (show (#G.edgeFinset : ℝ) ≤ 2 * (#(Reg.cut G c).edgeFinset : ℝ) by linarith)

end
end E571
