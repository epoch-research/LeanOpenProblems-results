import Submission.Shapes

/-!
# Energy images of quadratic rows

A nonconstant quadratic over an integral domain takes any given value at most
twice at distinct arguments. We use this over the integers and over `ZMod p`.
Representing a row by its tag, length and three coefficients gives small finite
families containing the entire true-energy or residue image of every relevant row.
-/

namespace AP138

/-- All true-energy labels in the row of tag `z`. -/
noncomputable def trueImage {k : ℕ} {Z : Type*} (w : Fin k → Z) (e : Fin k → ℕ) (z : Z) :
    Finset (Z × ℕ) := by
  classical exact (row w z).image (fun t ↦ (z, e t))

/-- All residue labels in the row of tag `z`, with modulus `p`. -/
noncomputable def modImage {k : ℕ} {Z : Type*} (w : Fin k → Z) (e : Fin k → ℕ) (z : Z) (p : ℕ) :
    Finset (Z × ℕ) := trueImage w (fun t ↦ e t % p) z

private def quad {R : Type*} [CommRing R] (A V D x : R) : R := A + V * x + D * x ^ 2

/-- Three equal polynomial values force two of their arguments to agree. -/
private lemma quadratic_collision {R : Type*} [CommRing R] [IsDomain R]
    {A V D x y z : R} (hD : D ≠ 0) (hxy : quad A V D x = quad A V D y)
    (hxz : quad A V D x = quad A V D z) : x = y ∨ x = z ∨ y = z := by
  by_contra! hn
  have factor {i j : R} (hne : i ≠ j) (h : quad A V D i = quad A V D j) :
      V + D * (i + j) = 0 := by
    have heq : (i - j) * (V + D * (i + j)) = 0 := calc
      _ = quad A V D i - quad A V D j := by unfold quad; ring
      _ = 0 := sub_eq_zero.mpr h
    exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hne)
  have h : D * (y - z) = 0 := calc
    _ = (V + D * (x + y)) - (V + D * (x + z)) := by ring
    _ = 0 := by rw [factor hn.1 hxy, factor hn.2.1 hxz, sub_self]
  exact hn.2.2 (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hD))

private lemma quadratic_fiber_bound {α R : Type*} [CommRing R] [IsDomain R]
    {s : Finset α} {P : α → Prop} [DecidablePred P] {x : ↥s → R} (hinj : Function.Injective x)
    {A V D c : R} (hD : D ≠ 0) (hf : ∀ i : ↥s, P i.val → quad A V D (x i) = c) :
    (s.filter P).card ≤ 2 := by
  by_contra! hbig
  obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := Finset.two_lt_card_iff.mp hbig
  obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb, hb'⟩ := Finset.mem_filter.mp hb
  obtain ⟨hd, hd'⟩ := Finset.mem_filter.mp hd
  have qa := hf ⟨a, ha⟩ ha'
  have qb := hf ⟨b, hb⟩ hb'
  have qd := hf ⟨d, hd⟩ hd'
  rcases quadratic_collision hD (qa.trans qb.symm) (qa.trans qd.symm) with h | h | h
  · exact hab (congrArg Subtype.val (hinj h))
  · exact had (congrArg Subtype.val (hinj h))
  · exact hbd (congrArg Subtype.val (hinj h))

section Rows

variable {k D : ℕ} {Z : Type*} {w : Fin k → Z} {e : Fin k → ℕ} {z : Z}

/-- A row is made up of positions in `Fin k`. -/
lemma card_row_le (w : Fin k → Z) (z : Z) : (row w z).card ≤ k := by
  simpa using Finset.card_le_univ (row w z)

/-- True-energy multiplicity is at most two in a row with nonzero leading coefficient. -/
theorem PolyRow.fiber_le_two (h : PolyRow w e z D) (hD : 0 < D) (v : ℕ) :
    ((row w z).filter (fun t ↦ e t = v)).card ≤ 2 := by
  obtain ⟨A, V, idx, hidx⟩ := h
  have hinj : Function.Injective (fun j : Fin (row w z).card ↦ (j.val : ℤ)) := by
    intro a b hab
    exact Fin.ext (Int.ofNat_inj.mp hab)
  refine quadratic_fiber_bound (hinj.comp idx.symm.injective) (A := A) (V := V) (D := (D : ℤ))
    (c := (v : ℤ)) (by positivity) ?_
  intro i hi
  change quad A V (D : ℤ) ((idx.symm i).val : ℤ) = v
  rw [← hi]
  simpa [quad, polyVal] using (hidx (idx.symm i)).symm

/-- In a good modular row, the quadratic is still nonconstant over the prime field.
All its local indices are distinct there because the word is shorter than the modulus. -/
theorem PolyRow.mod_fiber_le_two (h : PolyRow w e z D) {p : ℕ} (hp : p.Prime) (hkp : k < p)
    (hD : ¬ p ∣ D) (v : ℕ) : ((row w z).filter (fun t ↦ e t % p = v)).card ≤ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, V, idx, hidx⟩ := h
  have hlt (j : Fin (row w z).card) : j.val < p := j.isLt.trans_le ((card_row_le w z).trans hkp.le)
  have hinj : Function.Injective (fun j : Fin (row w z).card ↦ (j.val : ZMod p)) := by
    intro a b hab
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt (hlt a), ZMod.val_natCast_of_lt (hlt b)] using
      congrArg ZMod.val hab
  refine quadratic_fiber_bound (hinj.comp idx.symm.injective) (A := (A : ZMod p)) (V := (V : ZMod p))
    (D := (D : ZMod p)) (c := (v : ZMod p)) (mt (ZMod.natCast_eq_zero_iff D p).mp hD) ?_
  intro i hi
  change quad (A : ZMod p) V D ((idx.symm i).val : ZMod p) = v
  rw [← hi, ZMod.natCast_mod]
  simpa [quad, polyVal] using congrArg (fun n : ℤ ↦ (n : ZMod p)) (hidx (idx.symm i)).symm

private lemma row_card_le_of_fibers (w : Fin k → Z) (e : Fin k → ℕ) (z : Z)
    (h : ∀ v, ((row w z).filter (fun t ↦ e t = v)).card ≤ 2) :
    (row w z).card ≤ 2 * (trueImage w e z).card := by
  classical
  apply Finset.card_le_mul_card_image
  rintro ⟨y, v⟩ _
  refine le_trans (Finset.card_le_card ?_) (h v)
  intro t ht
  obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨ht, congrArg Prod.snd he⟩

/-- Row mass is at most twice its number of true-energy labels. -/
theorem PolyRow.card_le_two_mul_trueImage (h : PolyRow w e z D) (hD : 0 < D) :
    (row w z).card ≤ 2 * (trueImage w e z).card :=
  row_card_le_of_fibers w e z (h.fiber_le_two hD)

/-- Good row mass is at most twice its number of residue labels. -/
theorem PolyRow.card_le_two_mul_modImage (h : PolyRow w e z D) {p : ℕ} (hp : p.Prime) (hkp : k < p)
    (hD : ¬ p ∣ D) : (row w z).card ≤ 2 * (modImage w e z p).card :=
  row_card_le_of_fibers w _ z (h.mod_fiber_le_two hp hkp hD)

end Rows

section SelectedPositions

variable {k D : ℕ} {Z : Type*} {w : Fin k → Z} {e : Fin k → ℕ}
  {I : Finset (Fin k)} {T : Finset (Z × ℕ)}

/-- Charge selected positions to labels in `T`. It suffices to know the multiplicity
bound on the rows that the selected set actually visits. -/
private lemma card_le_two_mul_label_card (f : Z → Fin k → ℕ)
    (hf : ∀ i ∈ I, ∀ v, ((row w (w i)).filter (fun t ↦ f (w i) t = v)).card ≤ 2)
    (hmem : ∀ i ∈ I, (w i, f (w i) i) ∈ T) : I.card ≤ 2 * T.card := by
  classical
  apply Finset.card_le_mul_card_image_of_maps_to hmem 2
  rintro ⟨z, v⟩ _
  let S := I.filter (fun i ↦ (w i, f (w i) i) = (z, v))
  change S.card ≤ 2
  by_cases hne : S.Nonempty
  · obtain ⟨i, hi⟩ := hne
    obtain ⟨hi, hei⟩ := Finset.mem_filter.mp hi
    have hiz : w i = z := congrArg Prod.fst hei
    refine (Finset.card_le_card ?_).trans (hf i hi v)
    intro a ha
    obtain ⟨_, hea⟩ := Finset.mem_filter.mp ha
    have haz : w a = z := congrArg Prod.fst hea
    have hval : f (w a) a = v := congrArg Prod.snd hea
    have hw : w a = w i := haz.trans hiz.symm
    exact Finset.mem_filter.mpr ⟨mem_row.mpr hw, hw ▸ hval⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- Any set of positions with true labels in `T` has mass at most `2 * T.card`.
Here the common coefficient is positive, so all visited rows have bounded fibers. -/
theorem card_le_two_mul_trueLabel_card (h : ∀ z, PolyRow w e z D) (hD : 0 < D)
    (hmem : ∀ i ∈ I, (w i, e i) ∈ T) : I.card ≤ 2 * T.card :=
  card_le_two_mul_label_card (fun _ t ↦ e t) (fun i _ ↦ (h (w i)).fiber_le_two hD) hmem

/-- Any set of good positions with residue labels in `T` has mass at most `2 * T.card`.
Bad prime divisors on rows outside `I` do not matter. -/
theorem card_le_two_mul_modLabel_card {p : Z → ℕ} (h : ∀ z, PolyRow w e z D)
    (hp : ∀ z, (p z).Prime) (hkp : ∀ z, k < p z) (hD : ∀ i ∈ I, ¬ p (w i) ∣ D)
    (hmem : ∀ i ∈ I, (w i, e i % p (w i)) ∈ T) : I.card ≤ 2 * T.card :=
  card_le_two_mul_label_card (fun z t ↦ e t % p z)
    (fun i hi ↦ (h (w i)).mod_fiber_le_two (hp _) (hkp _) (hD i hi)) hmem

end SelectedPositions

/-- The standard digit energy satisfies the strict cutoff for the true-energy family. -/
lemma eWord_lt_energyBound {k B m a d : ℕ} (hB : 0 < B) (t : Fin k) :
    eWord k B m a d t < 1 + m * B ^ 2 := by
  calc
    eWord k B m a d t ≤ ∑ _i : Fin m, B ^ 2 := by
      unfold eWord energy dig
      exact Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (Nat.mod_lt ((a + t.val * d) / B ^ i.val) hB).le 2
    _ < 1 + m * B ^ 2 := by simp

/- All template families are coded by a tag, a length in `[0,k]`, and three
coefficients from a fixed alphabet. The filter records the size condition even
for codes not obtained from an actual row. -/

private abbrev Triple (U : ℕ) := Fin U × Fin U × Fin U

private noncomputable def run {Z : Type*} (z : Z) (l : ℕ) (g : ℕ → ℕ) : Finset (Z × ℕ) := by
  classical exact (Finset.range l).image (fun j ↦ (z, g j))

private noncomputable def family {Z : Type*} [Fintype Z] {U : ℕ} (k T : ℕ)
    (f : Z → Triple U → ℕ → ℕ) : Finset (Finset (Z × ℕ)) := by
  classical
  exact (Finset.univ.image (fun i : Z × Fin (k + 1) × Triple U ↦
    run i.1 i.2.1.val (f i.1 i.2.2))).filter (fun S ↦ T / 2 ≤ S.card)

private lemma family_card_le {Z : Type*} [Fintype Z] {U k T : ℕ} (f : Z → Triple U → ℕ → ℕ) :
    (family k T f).card ≤ Fintype.card Z * (k + 1) * U ^ 3 := by
  classical
  unfold family
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  simp [Triple, Nat.pow_succ, Nat.mul_assoc]

private lemma family_size {Z : Type*} [Fintype Z] {U k T : ℕ} {f : Z → Triple U → ℕ → ℕ}
    {S : Finset (Z × ℕ)} (hS : S ∈ family k T f) : T / 2 ≤ S.card := by
  classical exact (Finset.mem_filter.mp hS).2

private lemma trueImage_eq_run {k : ℕ} {Z : Type*} {w : Fin k → Z} {e : Fin k → ℕ}
    {z : Z} {g : ℕ → ℕ} (idx : Fin (row w z).card ≃ ↥(row w z))
    (hf : ∀ j, e (idx j).val = g j.val) : trueImage w e z = run z (row w z).card g := by
  classical
  ext x
  simp only [trueImage, run, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩
    let j := idx.symm ⟨t, ht⟩
    have hj : (idx j).val = t := by simp [j]
    exact ⟨j.val, j.isLt, by rw [← hf j, hj]⟩
  · rintro ⟨n, hn, rfl⟩
    let j : Fin (row w z).card := ⟨n, hn⟩
    exact ⟨(idx j).val, (idx j).property, by rw [hf j]⟩

private lemma image_mem_family {k T U : ℕ} {Z : Type*} [Fintype Z] {w : Fin k → Z}
    {e : Fin k → ℕ} {z : Z} {f : Z → Triple U → ℕ → ℕ} (idx : Fin (row w z).card ≃ ↥(row w z))
    (c : Triple U) (hf : ∀ j, e (idx j).val = f z c j.val) (hsize : T / 2 ≤ (trueImage w e z).card) :
    trueImage w e z ∈ family k T f := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, hsize⟩
  exact ⟨(z, ⟨(row w z).card, Nat.lt_succ_of_le (card_row_le w z)⟩, c), Finset.mem_univ _,
    (trueImage_eq_run idx hf).symm⟩

/-- A true-energy code stores `A`, the shifted signed coefficient `V + 2M`, and `D`. -/
private def trueEval (M : ℕ) (c : Triple (4 * M + 3)) (j : ℕ) : ℕ :=
  (polyVal c.1.val ((c.2.1.val : ℤ) - 2 * M) c.2.2.val j).toNat

/-- Finite family of true-energy images to protect. Actual rows of length at least
`max H 2` occur here, provided both the energies and the leading coefficient are below `M`. -/
noncomputable def trueTemplates (Z : Type*) [Fintype Z] (k M H : ℕ) : Finset (Finset (Z × ℕ)) :=
  family k H (fun _ ↦ trueEval M)

theorem trueTemplates_card_le (Z : Type*) [Fintype Z] (k M H : ℕ) :
    (trueTemplates Z k M H).card ≤ Fintype.card Z * (k + 1) * (4 * M + 3) ^ 3 :=
  family_card_le _

theorem card_of_mem_trueTemplates {Z : Type*} [Fintype Z] {k M H : ℕ} {S : Finset (Z × ℕ)}
    (hS : S ∈ trueTemplates Z k M H) : H / 2 ≤ S.card := family_size hS

/-- Coverage uses the entire row and does not require partitioning it into pieces. -/
theorem PolyRow.trueImage_mem_trueTemplates {k D M H : ℕ} {Z : Type*} [Fintype Z]
    {w : Fin k → Z} {e : Fin k → ℕ} {z : Z} (h : PolyRow w e z D) (hD : 0 < D) (hDM : D < M)
    (he : ∀ t, e t < M) (hrow : max H 2 ≤ (row w z).card) :
    trueImage w e z ∈ trueTemplates Z k M H := by
  have hmass := h.card_le_two_mul_trueImage hD
  have hsize : H / 2 ≤ (trueImage w e z).card := by omega
  obtain ⟨A, V, idx, hidx⟩ := h
  let j₀ : Fin (row w z).card := ⟨0, by omega⟩
  let j₁ : Fin (row w z).card := ⟨1, by omega⟩
  have h₀ : (e (idx j₀).val : ℤ) = A := by simpa [polyVal, j₀] using hidx j₀
  have h₁ : (e (idx j₁).val : ℤ) = A + V + D := by simpa [polyVal, j₁] using hidx j₁
  have he₀ := he (idx j₀).val
  have he₁ := he (idx j₁).val
  have hv : ((V + 2 * (M : ℤ)).toNat : ℤ) - 2 * M = V := by omega
  let a : Fin (4 * M + 3) := ⟨e (idx j₀).val, by omega⟩
  let v : Fin (4 * M + 3) := ⟨(V + 2 * (M : ℤ)).toNat, by omega⟩
  let d : Fin (4 * M + 3) := ⟨D, by omega⟩
  refine image_mem_family (f := fun _ ↦ trueEval M) idx (a, v, d) ?_ hsize
  intro j
  change e (idx j).val = (polyVal (e (idx j₀).val) (((V + 2 * (M : ℤ)).toNat : ℤ) - 2 * M) D j.val).toNat
  rw [h₀, hv, ← hidx j, Int.toNat_natCast]

private noncomputable def modEval {U : ℕ} (p : ℕ) (c : Triple U) (j : ℕ) : ℕ :=
  (quad (c.1.val : ZMod p) c.2.1.val c.2.2.val j).val

/-- Finite family of modular images to protect. Only rows with good modulus need
be represented; `p` is arbitrary in the definition. -/
noncomputable def modTemplates (Z : Type*) [Fintype Z] (k Q L : ℕ) (p : Z → ℕ) :
    Finset (Finset (Z × ℕ)) := family (U := Q + 1) k L (fun z ↦ modEval (p z))

theorem modTemplates_card_le (Z : Type*) [Fintype Z] (k Q L : ℕ) (p : Z → ℕ) :
    (modTemplates Z k Q L p).card ≤ Fintype.card Z * (k + 1) * (Q + 1) ^ 3 :=
  family_card_le _

theorem card_of_mem_modTemplates {Z : Type*} [Fintype Z] {k Q L : ℕ} {p : Z → ℕ}
    {S : Finset (Z × ℕ)} (hS : S ∈ modTemplates Z k Q L p) : L / 2 ≤ S.card := family_size hS

/-- The entire modular image of a sufficiently large good row belongs to the residue family. -/
theorem PolyRow.modImage_mem_modTemplates {k D Q L : ℕ} {Z : Type*} [Fintype Z]
    {w : Fin k → Z} {e : Fin k → ℕ} {z : Z} {p : Z → ℕ} (h : PolyRow w e z D)
    (hQ : ∀ y, p y ≤ Q) (hp : (p z).Prime) (hkp : k < p z) (hD : ¬ p z ∣ D)
    (hrow : L ≤ (row w z).card) : modImage w e z (p z) ∈ modTemplates Z k Q L p := by
  have hmass := h.card_le_two_mul_modImage hp hkp hD
  have hsize : L / 2 ≤ (modImage w e z (p z)).card := by omega
  obtain ⟨A, V, idx, hidx⟩ := h
  let : NeZero (p z) := ⟨hp.ne_zero⟩
  let code (x : ZMod (p z)) : Fin (Q + 1) := ⟨x.val, Nat.lt_succ_of_le (x.val_lt.le.trans (hQ z))⟩
  refine image_mem_family (e := fun t ↦ e t % p z) (f := fun y ↦ modEval (U := Q + 1) (p y))
    idx (code A, code V, code D) ?_ hsize
  intro j
  change e (idx j).val % p z = (quad ((A : ZMod (p z)).val : ZMod (p z))
    (V : ZMod (p z)).val (D : ZMod (p z)).val j.val).val
  rw [← ZMod.val_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  apply congrArg ZMod.val
  simpa [quad, polyVal] using congrArg (fun n : ℤ ↦ (n : ZMod (p z))) (hidx j)

end AP138
