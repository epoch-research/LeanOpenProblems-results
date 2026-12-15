import Submission.FormDual

/-! # Duality and packet replacement in the three bounded slots -/

noncomputable section
open Filter
namespace E773

variable [Scale] {W : Weights} {v f g h : Fam}

/-- Two swaps reverse the order without conjugating the value. -/
private theorem L_reverse (hs : ∀ᶠ i in U, SymWeight (W i)) (a b c d : Fam) :
    L W a b c d =ᶠ[U] L W d c b a := by
  filter_upwards [hs] with i hi
  unfold L
  rw [form4_swap12 _ _ _ hi (b i) (a i) (d i) (c i),
      form4_swap13 _ _ _ _ (d i) (c i) (b i) (a i), star_star]

/-- The isometry is either conjugation (slots 2 and 3) or the identity (slot 4).
Keeping it in the representation lets us compare differences as well as norms. -/
private def SlotDual (F : Fam → ℕ → ℂ) : Prop :=
  ∃ u : Fam, Bdd u ∧ ∃ σ : ℂ ≃ₗᵢ[ℝ] ℂ,
    ∀ x : Fam, Supp x → ∀ᶠ i in U, F x i = σ (pair x u i)

private theorem dual_second (hw : BddW W) (hs : ∀ᶠ i in U, SymWeight (W i))
    (hv : Ltwo v) (hg : Bdd g) (hh : Bdd h) : SlotDual (fun x => L W v x g h) := by
  obtain ⟨u,hu,hd⟩ := dual_one (f := v) (g := h) (h := g) hw (.inl ⟨hv,hh,hg⟩)
  refine ⟨u,hu,Complex.conjLIE,fun x hx => ?_⟩
  filter_upwards [hs,hd,hx] with i hi hdi hxi
  exact (form4_swap12 _ _ _ hi (x i) (v i) (h i) (g i)).trans (congrArg star (hdi _ hxi))

private theorem dual_third (hw : BddW W) (hv : Ltwo v) (hf : Bdd f) (hh : Bdd h) :
    SlotDual (fun x => L W v f x h) := by
  obtain ⟨u,hu,hd⟩ := dual_one (f := h) (g := v) (h := f) hw (.inr (.inl ⟨hh,hv,hf⟩))
  refine ⟨u,hu,Complex.conjLIE,fun x hx => ?_⟩
  filter_upwards [hd,hx] with i hdi hxi
  exact (form4_swap13 _ _ _ (W i) (x i) (h i) (v i) (f i)).trans (congrArg star (hdi _ hxi))

private theorem dual_fourth (hw : BddW W) (hs : ∀ᶠ i in U, SymWeight (W i))
    (hv : Ltwo v) (hf : Bdd f) (hg : Bdd g) : SlotDual (fun x => L W v f g x) := by
  obtain ⟨u,hu,hd⟩ := dual_one (f := g) (g := f) (h := v) hw (.inr (.inr ⟨hg,hf,hv⟩))
  refine ⟨u,hu,LinearIsometryEquiv.refl ℝ ℂ,fun x hx => ?_⟩
  filter_upwards [L_reverse hs v f g x,hd,hx] with i hi hdi hxi
  exact hi.trans (hdi _ hxi)

private theorem SlotDual.stable {F : Fam → ℕ → ℂ} (hd : SlotDual F) {x y : Fam}
    (hx : Bdd x) (hy : Bdd y) (ht : Tiny (sqH (x-y))) : Tiny (vc (F x - F y)) := by
  obtain ⟨u,hu,σ,hσ⟩ := hd
  have heq : vc (F x - F y) = vc (pair (x-y) u) := by
    rw [pair_sub_left]
    to_ev
    filter_upwards [hσ x hx.1,hσ y hy.1] with i hxi hyi
    rw [Pi.sub_apply, hxi, hyi, ← map_sub σ, σ.norm_map, Pi.sub_apply]
  rw [heq]
  exact tiny_pair_of_sqH ht hu.ltwo.2

private theorem tiny_diff_trans {a b c : ℕ → ℂ} (hab : Tiny (vc (a-b))) (hbc : Tiny (vc (b-c))) :
    Tiny (vc (a-c)) := by
  refine (hab.add hbc).mono (vc_nonneg _) ?_
  rw [← sub_add_sub_cancel a b c]
  exact vc_add_le _ _

/-- Tiny L² changes in the bounded slots give a tiny error in the form, with the
first slot merely L²-bounded. -/
theorem L_packet_stability (hw : BddW W) (hs : ∀ᶠ i in U, SymWeight (W i))
    {f' g' h' : Fam} (hv : Ltwo v) (hf : Bdd f) (hg : Bdd g) (hh : Bdd h)
    (hf' : Bdd f') (hg' : Bdd g') (hh' : Bdd h')
    (h1 : Tiny (sqH (f-f'))) (h2 : Tiny (sqH (g-g'))) (h3 : Tiny (sqH (h-h'))) :
    Tiny (vc (fun i => L W v f g h i - L W v f' g' h' i)) := by
  exact tiny_diff_trans ((dual_second hw hs hv hg hh).stable hf hf' h1)
    (tiny_diff_trans ((dual_third hw hv hf' hh).stable hg hg' h2)
      ((dual_fourth hw hs hv hf' hg').stable hh hh' h3))

/-- If the form is large, so is the squared norm obtained by inserting the dual.
Detecting the dual therefore gives a single packet that preserves largeness. -/
private theorem SlotDual.replace {F : Fam → ℕ → ℂ} (hd : SlotDual F)
    (detect : ∀ y : Fam, Bdd y → ¬ Tiny (vc (F y)) → Detect 30 y)
    {x : Fam} (hx : Bdd x) (hn : ¬ Tiny (vc (F x))) :
    ∃ p, Pack 30 p ∧ ¬ Tiny (vc (F p)) := by
  obtain ⟨u,hu,σ,hσ⟩ := hd
  have heq (y : Fam) (hy : Bdd y) : vc (F y) = vc (pair u y) := by
    rw [vc_pair_comm u y]
    to_ev
    filter_upwards [hσ y hy.1] with i hi
    rw [hi, σ.norm_map]
  have hlarge : ¬ Tiny (vc (F u)) := by
    rw [heq u hu, vc_pair_self]
    rw [heq x hx] at hn
    exact fun ht => hn (tiny_pair_of_sqH ht hx.ltwo.2)
  obtain ⟨p,hp,hup⟩ := detect u hu hlarge
  exact ⟨p,hp,by rwa [heq p hp.bdd]⟩

/-- Put the L² input last for extraction; the two links cover all bounded slots. -/
private theorem detect_bounded_slots (hs : ∀ᶠ i in U, SymWeight (W i))
    (he : Extraction W) (hr : Rigidity) (hv : Ltwo v) (hf : Bdd f) (hg : Bdd g) (hh : Bdd h)
    (hn : ¬ Tiny (vc (L W v f g h))) : Detect 30 f ∧ Detect 30 g ∧ Detect 30 h := by
  have heq : vc (L W v f g h) = vc (L W h g f v) := by
    to_ev
    filter_upwards [L_reverse hs v f g h] with i hi
    rw [hi]
  rw [heq] at hn
  obtain ⟨hg',hf'⟩ := he h g f v hh hg hf hv hn
  obtain ⟨dh,dg⟩ := hr h g hh hg hg'
  exact ⟨(hr h f hh hf hf').2,dg,dh⟩

/-- Substitute one packet at a time in the bounded slots, then detect the L² input. -/
theorem inverse_of_last (hw : BddW W) (hs : ∀ᶠ i in U, SymWeight (W i))
    (he : Extraction W) (hr : Rigidity) (hl : LastSlot W) : Inverse W := by
  intro v f g h hv hf hg hh hn
  obtain ⟨p,hp,hnp⟩ := (dual_second hw hs hv hg hh).replace
    (fun _ hx ht => (detect_bounded_slots hs he hr hv hx hg hh ht).1) hf hn
  obtain ⟨q,hq,hnq⟩ := (dual_third hw hv hp.bdd hh).replace
    (fun _ hx ht => (detect_bounded_slots hs he hr hv hp.bdd hx hh ht).2.1) hg hnp
  obtain ⟨s,hs',hns⟩ := (dual_fourth hw hs hv hp.bdd hq.bdd).replace
    (fun _ hx ht => (detect_bounded_slots hs he hr hv hp.bdd hq.bdd hx ht).2.2) hh hnq
  exact hl v p q s hv hp hq hs' hns

end E773
