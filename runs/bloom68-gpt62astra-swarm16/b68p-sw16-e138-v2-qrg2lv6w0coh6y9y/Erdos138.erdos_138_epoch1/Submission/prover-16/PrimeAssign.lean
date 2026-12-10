import Submission.PrimeSupport
/-! Random prime palettes for a bounded family of compressed label words. -/
open Finset Real
namespace Erdos138.PrimeSupport

private lemma biUnion_bound {α β : Type*} [DecidableEq β] {s : Finset α} {f : α → Finset β}
    {L : ℝ} (h : ∀ a ∈ s, ((f a).card:ℝ) ≤ L) :
    ((s.biUnion f).card:ℝ) ≤ s.card * L := by
  calc
    _ ≤ ((∑ a ∈ s, (f a).card : ℕ) : ℝ) := by exact_mod_cast (card_biUnion_le (s := s) (t := f))
    _ = ∑ a ∈ s, ((f a).card:ℝ) := by norm_cast
    _ ≤ ∑ _a ∈ s, L := sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul]

/-- A cap on the number of labels assigned to a forbidden set. -/
theorem exists_cap_palette {α β γ : Type*} [Fintype α] [DecidableEq β] (s : Finset β) (hs : s.Nonempty)
    (edges : Finset (Finset α)) (ws : Finset γ) (bad : γ → Finset β)
    {k t : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hbad : ∀ w ∈ ws, ((bad w).card:ℝ) ≤ b)
    (hedge : ∀ e ∈ edges, e.card ≤ k)
    (hsmall : (edges.card:ℝ) * ws.card * ((k:ℝ)*b/s.card)^t < 1) :
    ∃ ell : α → β, (∀ i, ell i ∈ s) ∧ ∀ e ∈ edges, ∀ w ∈ ws,
      (e.filter fun i => ell i ∈ bad w).card < t := by
  classical
  let : Nonempty ↥s := ⟨hs.choose, hs.choose_spec⟩
  let Ω := α → ↥s
  let Ωn := Fintype.card Ω
  have hp0 := Finset.card_pos.mpr hs
  have hp : (0:ℝ) < s.card := by exact_mod_cast hp0
  let badset (w : γ) := univ.filter (fun x : ↥s => (x:β) ∈ bad w)
  let event (w : γ) (S : Finset α) : Finset Ω :=
    Fintype.piFinset (fun i => if i ∈ S then badset w else univ)
  have hcard (w) (hw : w ∈ ws) (S : Finset α) :
      ((event w S).card:ℝ) ≤ (Ωn:ℝ) * (b/s.card)^S.card := by
    have hbc : ((badset w).card:ℝ) ≤ b := by
      apply le_trans _ (hbad w hw)
      apply Nat.cast_le.mpr
      rw [← card_image_of_injective (badset w) Subtype.val_injective]
      apply Finset.card_le_card
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hy).2
    have hcount : (event w S).card = (badset w).card ^ S.card * s.card ^ (Sᶜ.card) := by
      unfold event
      rw [Fintype.card_piFinset, ← Finset.prod_mul_prod_compl S]
      congr 1
      · exact (Finset.prod_congr rfl (by
          intro i hi; simp [hi]) (g := fun _ => (badset w).card)).trans (Finset.prod_const _)
      · exact (Finset.prod_congr rfl (by
          intro i hi; simp [Finset.mem_compl.mp hi]) (g := fun _ => s.card)).trans (Finset.prod_const _)
    have hω : Ωn = s.card ^ (S.card + Sᶜ.card) := by
      simp [Ωn, Ω, Finset.card_compl, Nat.add_sub_of_le (Finset.card_le_univ S)]
    rw [hcount, hω]
    push_cast
    rw [div_pow, pow_add]
    have hpu : (s.card:ℝ)^S.card ≠ 0 := by positivity
    field_simp
    gcongr
  let edge_bad (e : Finset α) (w : γ) := (e.powersetCard t).biUnion (event w)
  have hec (e) (he : e ∈ edges) (w) (hw : w ∈ ws) :
      ((edge_bad e w).card:ℝ) ≤ (Ωn:ℝ)*((k:ℝ)*b/s.card)^t := by
    calc
      _ ≤ ((e.powersetCard t).card:ℝ) * ((Ωn:ℝ) * (b/s.card)^t) := by
        apply biUnion_bound
        intro S hS
        simpa [(Finset.mem_powersetCard.mp hS).2] using hcard w hw S
      _ ≤ (k:ℝ)^t * ((Ωn:ℝ)*(b/s.card)^t) := by
        gcongr
        exact_mod_cast ((Finset.card_powersetCard ..).le.trans <| (Nat.choose_le_pow _ _).trans
          (Nat.pow_le_pow_left (hedge e he) _))
      _ = _ := by ring
  let all_bad : Finset Ω := edges.biUnion (fun e => ws.biUnion (edge_bad e))
  have hlt : all_bad.card < Ωn := by
    have hωp : (0:ℝ) < Ωn := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Ω)
    have hi : (all_bad.card:ℝ) ≤ (edges.card:ℝ) * (ws.card * ((Ωn:ℝ)*((k:ℝ)*b/s.card)^t)) := by
      apply biUnion_bound; intro e he
      exact biUnion_bound (hec e he)
    exact_mod_cast hi.trans_lt (by nlinarith [mul_lt_mul_of_pos_right hsmall hωp] : _ < (Ωn:ℝ))
  obtain ⟨f,-,hf⟩ := exists_mem_notMem_of_card_lt_card (t := (univ:Finset Ω))
    (by simpa [Ωn] using hlt)
  refine ⟨fun i => f i, fun i => (f i).property, fun e he w hw => ?_⟩
  by_contra! hg
  obtain ⟨S,hS,hSc⟩ := Finset.exists_subset_card_eq hg
  apply hf
  refine Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_biUnion.mpr ⟨w,hw, ?_⟩⟩
  refine Finset.mem_biUnion.mpr ⟨S,Finset.mem_powersetCard.mpr ⟨hS.trans (Finset.filter_subset _ _),hSc⟩,
    Fintype.mem_piFinset.mpr (fun i => ?_)⟩
  by_cases hsi : i ∈ S
  · simpa [hsi,badset] using (Finset.mem_filter.mp (hS hsi)).2
  · simp [hsi]

/-- Simultaneously cap every E ≤ H on every compressed edge, with palette in (m,m²]. -/
theorem exists_prime_cap {α : Type*} [Fintype α] (edges : Finset (Finset α))
    {m k t H : ℕ} (hm : 1024 ≤ m) (hH : 1 ≤ H) (hedge : ∀ e ∈ edges, e.card ≤ k)
    (hs : (edges.card:ℝ) * H * ((k:ℝ)*(2*Real.log H)/m)^t < 1) :
    ∃ ell : α → ℕ, (∀ i, (ell i).Prime ∧ m < ell i ∧ ell i ≤ m^2) ∧
      ∀ e ∈ edges, ∀ E : ℕ, 0 < E → E ≤ H → (e.filter fun i => ell i ∣ E).card < t := by
  classical
  obtain ⟨s,hcard,hps⟩ := square_palette m hm
  have hb : 0 ≤ 2*Real.log H := mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hH))
  have h2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢; linarith
  have hbnd (E : ℕ) (hE : E ∈ Finset.Icc 1 H) : ((s.filter (fun i => i ∣ E)).card:ℝ) ≤ 2*log H := by
    have he := Finset.mem_Icc.mp hE
    have h := degenerate_card_mul_le (ell := id) (u := s) (E := E) (by omega)
      (fun _ _ _ _ h' => h') (fun i hi => (hps i hi).1) (L:=log 2) (by
        intro i hi
        rw [Real.exp_log (by norm_num)]
        exact_mod_cast (hps i hi).1.two_le)
    simp only [id_eq] at h
    have h' := Real.log_le_log (show 0 < (E:ℝ) by exact_mod_cast he.1) (show (E:ℝ) ≤ H by exact_mod_cast he.2)
    have := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ (s.filter (fun i => i ∣ E)).card by positivity)
    linarith
  obtain ⟨ell,hell,hh⟩ := exists_cap_palette s (Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)) edges
    (Finset.Icc 1 H) (fun E => s.filter (· ∣ E)) hb hbnd hedge (t:=t) (by
      simp only [Nat.card_Icc, Nat.add_sub_cancel]
      apply lt_of_le_of_lt _ hs
      gcongr)
  refine ⟨ell,fun i => hps _ (hell i),fun e he E hp htop => ?_⟩
  simpa [hell] using hh e he E (Finset.mem_Icc.mpr ⟨hp,htop⟩)

end Erdos138.PrimeSupport

namespace Erdos138.PrimeSupport
/-- Raw-word form, for the same compressed word family as `exists_trunc_word`. -/
theorem exists_prime_word {α : Type*} [Fintype α] [DecidableEq α] {k m t H : ℕ}
    (F : Finset (Fin k → α)) (hm : 1024 ≤ m) (hH : 1 ≤ H)
    (hs : (F.card:ℝ) * H * ((k:ℝ)*(2*Real.log H)/m)^t < 1) :
    ∃ ell : α → ℕ, (∀ i, (ell i).Prime ∧ m < ell i ∧ ell i ≤ m^2) ∧
      ∀ w ∈ F, ∀ E : ℕ, 0 < E → E ≤ H → ((univ.image w).filter fun i => ell i ∣ E).card < t := by
  classical
  let edges := F.image (fun w => univ.image w)
  have hec : edges.card ≤ F.card := Finset.card_image_le
  obtain ⟨ell,he,hh⟩ := exists_prime_cap edges hm hH (k:=k) (t:=t) (by
    intro e he
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp he
    simpa using (Finset.card_image_le (f:=w) (s:=univ))) (by
    apply lt_of_le_of_lt _ hs
    have hp : (0:ℝ) ≤ Real.log H := Real.log_nonneg (by exact_mod_cast hH)
    gcongr)
  exact ⟨ell,he, fun w hw => hh _ (Finset.mem_image.mpr ⟨w,hw,rfl⟩)⟩
end Erdos138.PrimeSupport