import Mathlib

/-! # Root banks for finite set systems

A deterministic multicover, independent of any graph structure. -/

namespace EG

variable {V ι : Type*} [DecidableEq V]

/-- Keep selecting a point incident to at least `t` remaining labels. The labels left
at the end have point-degrees less than `t`. Each selected point costs `t` labels. -/
private theorem root_greedy_pass (X : Finset V) (I : Finset ι) (N : ι → Finset V)
    {t : ℕ} (ht : 0 < t) :
    ∃ (B : Finset V) (J : Finset ι), B ⊆ X ∧ J ⊆ I ∧ B.card * t + J.card ≤ I.card ∧
      (∀ i ∈ I, i ∈ J ∨ ∃ x ∈ B, x ∈ N i) ∧
      ∀ x ∈ X, (J.filter (fun i ↦ x ∈ N i)).card < t := by
  classical
  by_cases h : ∃ x ∈ X, t ≤ (I.filter (fun i ↦ x ∈ N i)).card
  · obtain ⟨x, hx, hdeg⟩ := h
    let K := I.filter (fun i ↦ x ∉ N i)
    have hsplit : (I.filter (fun i ↦ x ∈ N i)).card + K.card = I.card :=
      Finset.card_filter_add_card_filter_not _
    have hlt : K.card < I.card := by omega
    obtain ⟨B, J, hB, hJ, hc, hcov, hstop⟩ := root_greedy_pass X K N ht
    refine ⟨insert x B, J, Finset.insert_subset hx hB, hJ.trans (Finset.filter_subset _ _),
      ?_, ?_, hstop⟩
    · calc
        (insert x B).card * t + J.card ≤ (B.card + 1) * t + J.card := by
          gcongr; exact Finset.card_insert_le _ _
        _ ≤ I.card := by rw [Nat.add_mul, Nat.one_mul]; omega
    · intro i hi
      by_cases hxi : x ∈ N i
      · exact Or.inr ⟨x, Finset.mem_insert_self _ _, hxi⟩
      · rcases hcov i (Finset.mem_filter.mpr ⟨hi, hxi⟩) with hj | ⟨y, hy, hyi⟩
        · exact Or.inl hj
        · exact Or.inr ⟨y, Finset.mem_insert_of_mem hy, hyi⟩
  · refine ⟨∅, I, Finset.empty_subset _, fun _ hi ↦ hi, by simp, fun _ hi ↦ Or.inl hi, ?_⟩
    exact fun x hx ↦ Nat.lt_of_not_ge (fun hx' ↦ h ⟨x, hx, hx'⟩)
termination_by I.card

/-- If every remaining label has degree at least `d` and every point has degree at
most `t`, then there are at most `q*t` labels, provided `|X| ≤ q*d`. -/
private theorem root_residual_bound (X : Finset V) (J : Finset ι) (N : ι → Finset V)
    {q d t : ℕ} (hd : 0 < d) (hX : X.card ≤ q * d)
    (hNX : ∀ i ∈ J, N i ⊆ X) (hN : ∀ i ∈ J, d ≤ (N i).card)
    (hdeg : ∀ x ∈ X, (J.filter (fun i ↦ x ∈ N i)).card ≤ t) : J.card ≤ q * t := by
  classical
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    J.card * d ≤ X.card * t := by
      apply Finset.card_mul_le_card_mul (fun (i : ι) (x : V) ↦ x ∈ N i) _ hdeg
      intro i hi
      exact (hN i hi).trans (Finset.card_le_card (fun x hx ↦
        (Finset.mem_bipartiteAbove _).mpr ⟨hNX i hi hx, hx⟩))
    _ ≤ q * d * t := Nat.mul_le_mul_right _ hX
    _ = q * t * d := by ac_rfl

/-- A single hitting set. A pass with threshold `b^j` reduces `q*b^(j+1)` labels
to at most `q*b^j`, at a cost of at most `q*b` points. -/
private theorem root_single_hit (X : Finset V) (I : Finset ι) (N : ι → Finset V)
    {q d b : ℕ} (k : ℕ) (hd : 0 < d) (hb : 0 < b) (hX : X.card ≤ q * d)
    (hI : I.card ≤ q * b^k) (hNX : ∀ i ∈ I, N i ⊆ X) (hN : ∀ i ∈ I, d ≤ (N i).card) :
    ∃ B : Finset V, B ⊆ X ∧ B.card ≤ (k + 1) * (q * b) ∧ ∀ i ∈ I, ∃ x ∈ B, x ∈ N i := by
  classical
  induction k generalizing I with
  | zero =>
    have hne (i : I) : (N i).Nonempty := Finset.card_pos.mp (hd.trans_le (hN i i.2))
    choose f hf using hne
    refine ⟨I.attach.image f, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hNX i i.2 (hf i)
    · calc
        (I.attach.image f).card ≤ I.attach.card := Finset.card_image_le
        _ = I.card := Finset.card_attach
        _ ≤ q := by simpa using hI
        _ ≤ (0 + 1) * (q * b) := by simpa using Nat.le_mul_of_pos_right q hb
    · intro i hi
      exact ⟨f ⟨i, hi⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), hf _⟩
  | succ k ih =>
    have hpos : 0 < b^k := pow_pos hb _
    obtain ⟨B, J, hB, hJ, hc, hcov, hstop⟩ := root_greedy_pass X I N hpos
    have hBsize : B.card ≤ q * b := by
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc
        B.card * b^k ≤ I.card := by omega
        _ ≤ q * b^(k+1) := hI
        _ = q * b * b^k := by rw [pow_succ]; ac_rfl
    have hNX' := fun i hi ↦ hNX i (hJ hi)
    have hN' := fun i hi ↦ hN i (hJ hi)
    have hJs := root_residual_bound X J N hd hX hNX' hN' (fun x hx ↦ (hstop x hx).le)
    obtain ⟨C, hC, hCsize, hCcov⟩ := ih J hJs hNX' hN'
    refine ⟨B ∪ C, Finset.union_subset hB hC, ?_, ?_⟩
    · calc
        (B ∪ C).card ≤ B.card + C.card := Finset.card_union_le _ _
        _ ≤ q * b + (k + 1) * (q * b) := Nat.add_le_add hBsize hCsize
        _ = (k + 1 + 1) * (q * b) := by ring
    · intro i hi
      rcases hcov i hi with hj | ⟨x, hx, hxi⟩
      · obtain ⟨x, hx, hxi⟩ := hCcov i hj
        exact ⟨x, Finset.mem_union_right _ hx, hxi⟩
      · exact ⟨x, Finset.mem_union_left _ hx, hxi⟩

/-- Deterministic multicover with adjustable integer parameters. In each round,
keep `r` distinct witnesses per label and find a hitting set avoiding those witnesses
*for that label*. The hitting sets themselves need not be pairwise disjoint. -/
theorem exists_root_multicover (X : Finset V) (I : Finset ι) (N : ι → Finset V)
    {q d b k r : ℕ} (hd : 0 < d) (hb : 0 < b) (hX : X.card ≤ q * d)
    (hI : I.card ≤ q * b^k) (hNX : ∀ i ∈ I, N i ⊆ X) (hN : ∀ i ∈ I, d + r ≤ (N i).card) :
    ∃ R : Finset V, R ⊆ X ∧ R.card ≤ r * ((k + 1) * (q * b)) ∧
      ∀ i ∈ I, r ≤ (R ∩ N i).card := by
  classical
  induction r with
  | zero => exact ⟨∅, Finset.empty_subset _, by simp, fun _ _ ↦ Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨R, hRX, hRs, hRhit⟩ := ih (fun i hi ↦ (Nat.le_succ _).trans (hN i hi))
    choose! T hsubT hcardT using fun i hi ↦ Finset.exists_subset_card_eq (hRhit i hi)
    let W (i : ι) := N i \ T i
    have hWd (i) (hi : i ∈ I) : d ≤ (W i).card := by
      have hsub : T i ⊆ N i := (hsubT i hi).trans Finset.inter_subset_right
      change d ≤ (N i \ T i).card
      rw [Finset.card_sdiff_of_subset hsub, hcardT i hi]
      have := hN i hi
      omega
    obtain ⟨B, hBX, hBs, hBhit⟩ := root_single_hit X I W k hd hb hX hI
      (fun i hi ↦ Finset.sdiff_subset.trans (hNX i hi)) hWd
    refine ⟨R ∪ B, Finset.union_subset hRX hBX, ?_, ?_⟩
    · calc
        (R ∪ B).card ≤ R.card + B.card := Finset.card_union_le _ _
        _ ≤ r * ((k + 1) * (q * b)) + (k + 1) * (q * b) := Nat.add_le_add hRs hBs
        _ = (r + 1) * ((k + 1) * (q * b)) := (Nat.succ_mul _ _).symm
    · intro i hi
      obtain ⟨x, hxB, hxW⟩ := hBhit i hi
      obtain ⟨hxi, hxT⟩ := Finset.mem_sdiff.mp hxW
      have hsub : insert x (T i) ⊆ (R ∪ B) ∩ N i := by
        apply Finset.insert_subset (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hxB, hxi⟩)
        intro y hy
        obtain ⟨hyR, hyi⟩ := Finset.mem_inter.mp (hsubT i hi hy)
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hyR, hyi⟩
      simpa only [Finset.card_insert_of_notMem hxT, hcardT i hi] using Finset.card_le_card hsub

/-- For `a ≥ 1024`, fewer than `(2*a)^100` sites, and at most `|X|` labels,
neighborhoods of size at least `a^48` have a bank of at most `a^70` sites
providing `a^3` distinct sites per label. -/
theorem exists_root_bank_many (X : Finset V) (I : Finset ι) (N : ι → Finset V) {a : ℕ}
    (ha : 1024 ≤ a) (hX : X.card < (2 * a)^100) (hI : I.card ≤ X.card)
    (hNX : ∀ i ∈ I, N i ⊆ X) (hN : ∀ i ∈ I, a^48 ≤ (N i).card) :
    ∃ R : Finset V, R ⊆ X ∧ R.card ≤ a^70 ∧ ∀ i ∈ I, a^3 ≤ (R ∩ N i).card := by
  have ha0 : 0 < a := by omega
  have hx : X.card ≤ a^63 * a^47 := calc
    X.card ≤ (2 * a)^100 := hX.le
    _ = 2^100 * a^100 := mul_pow _ _ _
    _ ≤ a^10 * a^100 := Nat.mul_le_mul_right _ (by
      calc (2 : ℕ)^100 = 1024^10 := by norm_num
           _ ≤ a^10 := Nat.pow_le_pow_left ha _)
    _ = a^63 * a^47 := by rw [← pow_add, ← pow_add]
  have hreserve : a^47 + a^3 ≤ a^48 := calc
    a^47 + a^3 ≤ a^47 + a^47 := Nat.add_le_add_left (Nat.pow_le_pow_right ha0 (by decide)) _
    _ = a^47 * 2 := by omega
    _ ≤ a^47 * a := Nat.mul_le_mul_left _ (by omega)
    _ = a^48 := (pow_succ _ _).symm
  obtain ⟨R, hRX, hRs, hRhit⟩ := exists_root_multicover X I N (b := a) (k := 47)
    (pow_pos ha0 47) ha0 hx (hI.trans hx) hNX (fun i hi ↦ hreserve.trans (hN i hi))
  refine ⟨R, hRX, hRs.trans ?_, hRhit⟩
  calc
    a^3 * ((47 + 1) * (a^63 * a)) = 48 * a^67 := by ring
    _ ≤ a * a^67 := Nat.mul_le_mul_right _ (by omega)
    _ = a^68 := by ring
    _ ≤ a^70 := Nat.pow_le_pow_right ha0 (by decide)

/-- The root-bank formulation requiring just `a` distinct roots at each label. -/
theorem exists_root_bank (X : Finset V) (I : Finset ι) (N : ι → Finset V) {a : ℕ}
    (ha : 1024 ≤ a) (hX : X.card < (2 * a)^100) (hI : I.card ≤ X.card)
    (hNX : ∀ i ∈ I, N i ⊆ X) (hN : ∀ i ∈ I, a^48 ≤ (N i).card) :
    ∃ R : Finset V, R ⊆ X ∧ R.card ≤ a^70 ∧ ∀ i ∈ I, a ≤ (R ∩ N i).card := by
  obtain ⟨R, hRX, hRs, hRhit⟩ := exists_root_bank_many X I N ha hX hI hNX hN
  have hsmall : a^1 ≤ a^3 := Nat.pow_le_pow_right (by omega) (by decide)
  exact ⟨R, hRX, hRs, fun i hi ↦ (by simpa using hsmall : a ≤ a^3).trans (hRhit i hi)⟩

/-- A scale-free version of the sampling bound. With `n = |X|`, the two Nat-power
inequalities say exactly that the bank has at most `n^(7/10)` points and supplies
at least `n^(1/50)` distinct points per label. Even the rounded-down degree
threshold `n.sqrt / 9` suffices. -/
theorem exists_root_bank_of_sqrt (X : Finset V) (I : Finset ι) (N : ι → Finset V)
    (hlarge : 1024^100 ≤ X.card) (hI : I.card ≤ X.card) (hNX : ∀ i ∈ I, N i ⊆ X)
    (hN : ∀ i ∈ I, X.card.sqrt / 9 ≤ (N i).card) :
    ∃ R : Finset V, R ⊆ X ∧ R.card^10 ≤ X.card^7 ∧ ∀ i ∈ I, X.card ≤ (R ∩ N i).card^50 := by
  let a := Nat.nthRoot 100 X.card
  have ha : 1024 ≤ a := (Nat.le_nthRoot_iff (by decide : 100 ≠ 0)).2 hlarge
  have hlo : a^100 ≤ X.card := Nat.pow_nthRoot_le (Or.inl (by decide : 100 ≠ 0))
  have hhi : X.card < (2 * a)^100 :=
    (Nat.lt_pow_nthRoot_add_one (by decide : 100 ≠ 0) X.card).trans_le
      (Nat.pow_le_pow_left (by change a + 1 ≤ 2 * a; omega) _)
  have hmin : a^48 ≤ X.card.sqrt / 9 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 9)).2
    calc
      a^48 * 9 ≤ a^48 * a^2 := Nat.mul_le_mul_left _
        ((by omega : 9 ≤ a).trans (Nat.le_self_pow (by decide : 2 ≠ 0) a))
      _ = a^50 := (pow_add _ 48 2).symm
      _ ≤ X.card.sqrt := Nat.le_sqrt'.2 (by rw [← pow_mul]; exact hlo)
  obtain ⟨R, hRX, hRs, hRhit⟩ := exists_root_bank_many X I N ha hhi hI hNX
    (fun i hi ↦ hmin.trans (hN i hi))
  refine ⟨R, hRX, ?_, ?_⟩
  · calc
      R.card^10 ≤ (a^70)^10 := Nat.pow_le_pow_left hRs _
      _ = (a^100)^7 := by rw [← pow_mul, ← pow_mul]
      _ ≤ X.card^7 := Nat.pow_le_pow_left hlo _
  · intro i hi
    have hstep : (2 * a)^2 ≤ a^3 := calc
      (2 * a)^2 = a^2 * 4 := by ring
      _ ≤ a^2 * a := Nat.mul_le_mul_left _ (by omega)
      _ = a^3 := (pow_succ _ _).symm
    calc
      X.card ≤ (2 * a)^100 := hhi.le
      _ = ((2 * a)^2)^50 := pow_mul _ 2 50
      _ ≤ (R ∩ N i).card^50 := Nat.pow_le_pow_left (hstep.trans (hRhit i hi)) _

end EG
