import Submission.PivotBlock

/-! # A pivot with bounded contribution to every entry of the Gram matrix -/

noncomputable section
namespace Erdos1083.Pivot
open Module

variable {I J K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {F : Subfield K} {B : LinearMap.BilinForm K (I → K)} {W : Plane I K}

/-- In either case it is the contribution to the pairing, not necessarily
both individual coordinates, that is bounded. -/
def Available (F : Subfield K) (B : LinearMap.BilinForm K (I → K)) (W : Plane I K)
    (v : J → I → K) : Prop :=
  (∃ e, UnitIn F B W e ∧ ∀ i j, StdBound (B (v i) e * B (v j) e)) ∨
  (∃ e f, PairIn F B W e f ∧ ∀ i j,
    StdBound (B (v i) e * B (v j) e - B (v i) f * B (v j) f))

private lemma line_bound {a x y : I → K} {r s m : K} (hm : StdBound m) (hm0 : 0 < m)
    (hd : m / 2 ≤ |B (r • a) (r • a)|) (he : B (s • a) (s • a) = 1 ∨ B (s • a) (s • a) = -1)
    (hx : |B x (r • a)| ≤ m) (hy : |B y (r • a)| ≤ m) :
    StdBound (B x (s • a) * B y (s • a)) := by
  have h : B x (s • a) * B y (s • a) * B (r • a) (r • a) =
      B (s • a) (s • a) * (B x (r • a) * B y (r • a)) := by
    simp only [B.smul_left, B.smul_right]
    ring
  apply (hm.add hm).of_abs_le
  apply (mul_le_mul_iff_left₀ ((half_pos hm0).trans_le hd)).mp
  rw [← abs_mul, h, abs_mul, (abs_eq zero_le_one).mpr he, one_mul, abs_mul,
    abs_of_nonneg (add_nonneg hm0.le hm0.le)]
  calc
    _ ≤ m * m := mul_le_mul hx hy (abs_nonneg _) hm0.le
    _ = (m+m) * (m/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (add_nonneg hm0.le hm0.le)

private lemma block_bound {v : J → I → K} {m t : K} (hm : StdBound m) (hm0 : 0 < m)
    (hmax : ∀ i j, |B (v i) (v j)| ≤ m) (i j k l : J)
    (hd : m*m ≤ 2 * disc B (v i) (v j))
    (ht : t * disc B (v i) (v j) = numer B (v i) (v j) (v k) (v l)) : StdBound t := by
  have triple (p q r s a b : J) :
      |B (v p) (v q) * B (v r) (v s) * B (v a) (v b)| ≤ m*m*m := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hmax _ _) (hmax _ _) (abs_nonneg _) hm0.le)
      (hmax _ _) (abs_nonneg _) (mul_nonneg hm0.le hm0.le)
  have h : |t * disc B (v i) (v j)| ≤ m*m*m + m*m*m + m*m*m + m*m*m := by
    rw [ht, numer]
    refine (abs_sub ..).trans (add_le_add ?_ (triple ..))
    refine (abs_sub ..).trans (add_le_add ?_ (triple ..))
    exact (abs_add_le ..).trans (add_le_add (triple ..) (triple ..))
  have hd0 : 0 < disc B (v i) (v j) := by linarith only [hd, mul_pos hm0 hm0]
  have eight : StdBound (8 : K) := by simpa using StdBound.nat (K := K) 8
  apply (eight.mul hm).of_abs_le
  apply (mul_le_mul_iff_left₀ hd0).mp
  rw [abs_mul, abs_of_pos hd0] at h
  refine h.trans ?_
  rw [abs_of_pos (show 0 < 8 * m by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hd hm0.le]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma partner (hW : DefOver F W) (hnd : W ⊓ ann B W = ⊥)
    {x : I → K} (hx : x ∈ W) (hx0 : x ≠ 0) : ∃ y ∈ W, Over F y ∧ B x y ≠ 0 := by
  by_contra! h
  have hp : x ∈ ann B W := by
    change W ≤ LinearMap.ker (B x)
    unfold DefOver at hW
    exact hW.ge.trans (Submodule.span_le.mpr fun _ hy => h _ hy.1 hy.2)
  exact hx0 ((Submodule.eq_bot_iff _).mp hnd x ⟨hx, hp⟩)

private lemma any_unit (hF : Euclid F) (hb : BOver F B) (hs : B.IsSymm)
    (hW : DefOver F W) (hnd : W ⊓ ann B W = ⊥) (hne : W ≠ ⊥) :
    ∃ e, UnitIn F B W e := by
  obtain ⟨x, hx, hx0⟩ := W.ne_bot_iff.mp hne
  obtain ⟨a, ha, hao, hxa⟩ := partner hW hnd hx hx0
  have ha0 : a ≠ 0 := fun h => hxa (by rw [h, map_zero])
  obtain ⟨b, hb', hbo, hab⟩ := partner hW hnd ha ha0
  obtain ⟨t, ht, hp⟩ := shift hs F (Or.inr hab)
  obtain ⟨r, _, he⟩ := normalize hF hb (W.add_mem ha (W.smul_mem t hb'))
    (fun i => F.add_mem (hao i) (F.mul_mem ht (hbo i))) hp
  exact ⟨_, he⟩

/-- When the Gram matrix vanishes, take a nonzero summand and extend its
null line to a hyperbolic pair. All the numerators then vanish. -/
private lemma null_pair (hF : Euclid F) (hb : BOver F B) (hs : B.IsSymm)
    (hW : DefOver F W) (hnd : W ⊓ ann B W = ⊥)
    {u : J → I → K} {c : J → K} (hu : ∀ j, Over F (u j)) (hw : ∀ j, u j ∈ W)
    (l : J) (hl : c l • u l ≠ 0) (hz : ∀ i j, B (c i • u i) (c j • u j) = 0) :
    Available F B W (fun i => c i • u i) := by
  obtain ⟨w, hw', hwo, hlw⟩ := partner hW hnd (W.smul_mem _ (hw l)) hl
  have hd : 0 < disc B (c l • u l) ((1 : K) • w) := by
    rw [one_smul, disc, hz l l, zero_mul, sub_zero]
    exact sq_pos_of_ne_zero hlw
  obtain ⟨e, f, hef, heq⟩ := make_pair hF hb hs (hw l) hw' (hu l) hwo hd
  refine Or.inr ⟨e, f, hef, fun i j => ?_⟩
  have h := heq (c i • u i) (c j • u j)
  simp only [numer, hz i l, hz j l, hz l l, mul_zero, zero_mul, add_zero, sub_zero] at h
  rw [(mul_eq_zero.mp h).resolve_right hd.ne']
  exact StdBound.zero

/-- Pivot on a large diagonal, or else use the pair attaining the maximum.
For the latter it suffices to test just one of the two diagonals. -/
lemma choose [Fintype J] (hF : Euclid F) (hb : BOver F B) (hs : B.IsSymm)
    (hW : DefOver F W) (hnd : W ⊓ ann B W = ⊥) (hne : W ≠ ⊥)
    {u : J → I → K} {c : J → K} (hu : ∀ j, Over F (u j)) (hw : ∀ j, u j ∈ W)
    (hpair : ∀ i j, StdBound (B (c i • u i) (c j • u j))) :
    Available F B W (fun i => c i • u i) := by
  let v (i : J) := c i • u i
  change Available F B W v
  by_cases hzero : ∀ i, v i = 0
  · obtain ⟨e, he⟩ := any_unit hF hb hs hW hnd hne
    refine Or.inl ⟨e, he, fun i j => ?_⟩
    simpa [hzero] using (StdBound.zero (K := K))
  obtain ⟨l, hl⟩ := not_forall.mp hzero
  let _ : Nonempty J := ⟨l⟩
  obtain ⟨⟨i, j⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun p : J × J => |B (v p.1) (v p.2)|) Finset.univ_nonempty
  let m := |B (v i) (v j)|
  have hV (p q : J) : |B (v p) (v q)| ≤ m := hmax (p, q) (Finset.mem_univ _)
  rcases (show 0 ≤ m from abs_nonneg _).eq_or_lt with h0 | h0
  · exact null_pair hF hb hs hW hnd hu hw l hl
      (fun p q => abs_nonpos_iff.mp ((hV p q).trans h0.ge))
  have hm : StdBound m := (hpair i j).of_abs_le (abs_abs _).le
  by_cases hd : m/2 ≤ |B (v i) (v i)|
  · have hn : B (u i) (u i) ≠ 0 := by
      intro h
      have := (half_pos h0).trans_le hd
      simp [v, h] at this
    obtain ⟨r, _, he⟩ := normalize hF hb (hw i) (hu i) hn
    exact Or.inl ⟨_, he, fun p q => line_bound hm h0 hd he.sq (hV p i) (hV q i)⟩
  have hdiag : B (v i) (v i) * B (v j) (v j) ≤ m/2 * m := by
    apply le_of_abs_le
    rw [abs_mul]
    exact mul_le_mul (le_of_not_ge hd) (hV j j) (abs_nonneg _) (half_pos h0).le
  have hdisc : m*m ≤ 2 * disc B (v i) (v j) := by
    have heq : B (v i) (v j) ^ 2 = m*m := (sq_abs _).symm.trans (sq m)
    rw [disc, heq]
    linarith only [hdiag]
  have hd0 : 0 < disc B (c i • u i) (c j • u j) := by
    change 0 < disc B (v i) (v j)
    linarith only [hdisc, mul_pos h0 h0]
  obtain ⟨e, f, hef, heq⟩ := make_pair hF hb hs (hw i) (hw j) (hu i) (hu j) hd0
  exact Or.inr ⟨e, f, hef, fun p q => block_bound hm h0 hV i j p q hdisc (heq (v p) (v q))⟩

end Erdos1083.Pivot
