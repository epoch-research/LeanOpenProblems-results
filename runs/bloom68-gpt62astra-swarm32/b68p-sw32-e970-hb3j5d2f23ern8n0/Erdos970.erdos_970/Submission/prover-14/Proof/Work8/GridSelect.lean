import Submission.Proof.Work8.GridTuple

/-! # Extraction of a centered box from the extended Rosser path sum

The local premise is literally a sum over positive antichain prefixes and over each
*extended residual state's path products*. The output has the numeric mask of
`Grid15.Box.select_row_box`, the target and axis ranges, and the centered discrepancy
required by `Grid15.select_word`. All occurrences and their masks are fixed before the
interval origin `x` is supplied.
-/

namespace Box8
open Grid15 Grid15.Box Pass31

/-- Numerical pairs with no ambiguity of signed occurrences. -/
def pairNames (P : Finset (List ℕ)) (J : List ℕ → Finset ℕ) : Finset (List ℕ × ℕ) :=
  P.biUnion fun ps => (J ps).image (Prod.mk ps)

@[simp] theorem mem_pairNames {P : Finset (List ℕ)} {J : List ℕ → Finset ℕ} {ps : List ℕ} {j : ℕ} :
    (ps,j) ∈ pairNames P J ↔ ps ∈ P ∧ j ∈ J ps := by simp [pairNames]

theorem sum_pairNames {Y : Type*} [AddCommMonoid Y] (P : Finset (List ℕ)) (J : List ℕ → Finset ℕ)
    (f : List ℕ × ℕ → Y) : ∑ z ∈ pairNames P J, f z = ∑ ps ∈ P, ∑ j ∈ J ps, f (ps,j) := by
  classical
  rw [pairNames, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun ps _ => Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)
  · intro ps _ qs _ hn
    apply Finset.disjoint_left.mpr
    intro _ ha hb
    obtain ⟨a,_,he⟩ := Finset.mem_image.mp ha
    obtain ⟨b,_,hq⟩ := Finset.mem_image.mp hb
    exact hn (congrArg Prod.fst (he.trans hq.symm))

/-- Shape metadata for a whole Cartesian prime rectangle. The cap on the *actual*
size `M` holds even after expanding every coordinate to its full dyad. -/
structure BoxShape (L T : ℝ) (Hmin Hmax M : ℕ) (g : Tuple) : Prop where
  arity_lo : Hmin ≤ g.n
  arity_hi : g.n+1 ≤ Hmax
  last_lo : L^(0.40*T) ≤ (2 : ℝ)^g.last
  last_hi : (2 : ℝ)^(g.last+1) ≤ L^(0.60*T)
  axis_lo (i : Fin g.n) : L^(0.40*T) ≤ (2 : ℝ)^(g.axis i)
  axis_cap (i : Fin g.n) (p : ℕ) (hp : p ∈ g.axes i) : p ≤ M
  last_cap (p : ℕ) (hp : p ∈ g.target) : p ≤ M

theorem GridPathShape.boxShape {L T : ℝ} {Hmin Hmax M : ℕ} {s : State} {ps : List ℕ}
    (g : GridPathShape L T Hmin Hmax s ps) (hM : s.E ≤ M + 1) :
    BoxShape L T Hmin Hmax M (asTuple ps).signature := by
  let t := asTuple ps
  have hℓ := tuple_length g.ne_nil
  have hT : t.last ∈ ps := tuple_last g.ne_nil ▸ List.getLast_mem _
  have hA (i : Fin t.n) : t.axis i ∈ ps := List.dropLast_subset ps (List.get_mem _ i)
  have last : (asTuple ps).last = (endState s ps).w := (tuple_last g.ne_nil).trans g.end_eq_last.symm
  constructor
  · change Hmin ≤ t.n
    have h := g.length_lo
    dsimp [t]; omega
  · exact hℓ.trans_le g.length_hi
  · change _ ≤ (2 : ℝ) ^ Nat.log 2 t.last
    simpa only [Nat.log2_eq_log_two] using g.dyad_lo t.last hT
  · change (2 : ℝ) ^ (Nat.log 2 (asTuple ps).last + 1) ≤ _
    simpa only [last, Nat.log2_eq_log_two] using g.last_dyad_hi
  · intro i
    change _ ≤ (2 : ℝ) ^ Nat.log 2 (t.axis i)
    simpa only [Nat.log2_eq_log_two] using g.dyad_lo _ (hA i)
  · intro i p hp
    exact full_bin_le_of_passed g.passed (hA i) hM (by
      change p ∈ Grid15.Box.primeDyad (Nat.log 2 (t.axis i)) at hp
      simpa only [Nat.log2_eq_log_two, Box8.primeDyad, Grid15.Box.primeDyad] using hp)
  · intro p hp
    exact full_bin_le_of_passed g.passed hT hM (by
      change p ∈ Grid15.Box.primeDyad (Nat.log 2 t.last) at hp
      simpa only [Nat.log2_eq_log_two, Box8.primeDyad, Grid15.Box.primeDyad] using hp)

/-- Named occurrence discrepancy for one squarefree extension. -/
noncomputable def discrepancy (M : ℕ) (x : ℤ) (ps : List ℕ) (j : ℕ) : ℝ :=
  (row (ps.prod*j) x M : ℝ) - M / (ps.prod*j : ℕ)

/-- A checked decoder box of the prescribed numeric family (finite form). -/
structure HasBox (F : Finset (List ℕ × ℕ)) (c : List ℕ → ℕ → ℝ) (M Hmin H k : ℕ) (L T Q : ℝ)
    (x : ℤ) (g : Tuple) (j : ℕ) (b : Bool) : Prop where
  key_mem : g ∈ (packNames F).image (fun z => z.1.signature)
  shape : BoxShape L T Hmin H M g
  cofactor_pos : 0 < j
  cofactor_scale : (j : ℝ)*g.scale ≤ (M : ℝ)*L^k
  volume_pos : 0 < g.volume
  weight_le_one : ∀ s t, |weight (packNames F) (atTuple c) g j b s t| ≤ 1
  weight_valid : ∀ s t, weight (packNames F) (atTuple c) g j b s t ≠ 0 →
    s.Prime ∧ ValidTuple j t ∧ s.Coprime (shiftStep j t)
  centered : (Q / ((M : ℝ)*L^k*(2*(1+Real.log M))^H) - 1/(2:ℝ)^g.last)*g.volume ≤
    ∑ s ∈ g.target, ∑ t ∈ Fintype.piFinset g.axes, weight (packNames F) (atTuple c) g j b s t *
      ((row (s*shiftStep j t) x M : ℝ) - (row (shiftStep j t) x M : ℝ)/s)

/-- Select one complete box with good bias from an aggregate signed discrepancy. The
terms are named by actual prefix lists and *positive* cofactor `j`. -/
theorem select_path_box {s : State} (F : Finset (List ℕ × ℕ)) (c : List ℕ → ℕ → ℝ)
    (x : ℤ) {L T Q : ℝ} {M k Hmin H : ℕ} (hM : 0 < M) (hL : 0 < L) (hQ : 0 < Q)
    (hcap : s.E ≤ M + 1) (hs : ∀ z ∈ F, GridPathShape L T Hmin H s z.1)
    (hj : ∀ z ∈ F, 0 < z.2 ∧ (∀ p ∈ z.2.primeFactors, p < (endState s z.1).w) ∧
      (z.2 : ℝ)*z.1.prod ≤ (M : ℝ)*L^k)
    (hw : ∀ z ∈ F, |c z.1 z.2| ≤ 1)
    (hgain : Q ≤ |∑ z ∈ F, c z.1 z.2 * discrepancy M x z.1 z.2|) :
    ∃ g j b, HasBox F c M Hmin H k L T Q x g j b := by
  have hfit (z : Tuple × ℕ) (hz : z ∈ packNames F) : z.1.Fits M H := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    exact (hs v hv).asTuple_fits hcap
  have hval (z : Tuple × ℕ) (hz : z ∈ packNames F) : z.1.last.Prime ∧ ValidTuple z.2 z.1.axis ∧
      z.1.last.Coprime (shiftStep z.2 z.1.axis) := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    exact (hs v hv).asTuple_valid (hj v hv).1 (hj v hv).2.1
  have hbound (z : Tuple × ℕ) (hz : z ∈ packNames F) : 0 < z.2 ∧ (z.2 : ℝ)*z.1.product ≤ (M : ℝ)*L^k := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    simpa only [tuple_product (hs v hv).ne_nil] using And.intro (hj v hv).1 (hj v hv).2.2
  have hcoef (z : Tuple × ℕ) (hz : z ∈ packNames F) : |atTuple c z| ≤ 1 := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    simpa only [atTuple, path_tuple (hs v hv).ne_nil] using hw v hv
  have hsum : Q ≤ |∑ z ∈ packNames F, atTuple c z * rowError M x z| := by
    rw [sum_path_error _ _ _ _ (fun v hv => (hs v hv).ne_nil)]; exact hgain
  obtain ⟨g,hg,j,hjpos,hjU,b,hv,hw',hval',ha⟩ := select_row_box (packNames F) (atTuple c)
    M H k L x hM hL hQ hfit hval hbound hcoef hsum
  have hsig : BoxShape L T Hmin H M g := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨v,hF,rfl⟩ := Finset.mem_image.mp hz
    exact (hs v hF).boxShape hcap
  refine ⟨g,j,b,hg,hsig,hjpos,hjU,hv,hw',hval',row_box_center M x g hjpos _ (fun i _ t _ => hw' i t) ?_⟩
  simpa only [Tuple.volume, Nat.cast_mul, Nat.cast_prod, mul_assoc] using ha

/-- Extend only the residual level, keeping the genuine last-prime cutoff. -/
noncomputable def extendLower (s : State) (U : ℝ) (ps : List ℕ) : State :=
  ⟨(endState s ps).E * U, (endState s ps).w, false⟩

/-- The numerical sign on a named squarefree suffix, independent of the origin. -/
def muLength (_ps : List ℕ) (j : ℕ) : ℝ := (-1 : ℝ)^j.primeFactorsList.length

/-- All prefix/cofactor names of the selected positive forest, without identifying
occurrences merely by their total modulus. The scale and level need not be natural. -/
noncomputable def extensionNames (s : State) (t U : ℝ) : Finset (List ℕ × ℕ) :=
  pairNames (s.targetPaths t) (fun ps => (extendLower s U ps).pathProducts)

/-- Recover the factor cutoff and real support product bound from actual suffix paths. -/
theorem extension_mem {s : State} {L T U : ℝ} {Hmin H : ℕ} {v : List ℕ × ℕ}
    (hU : 1 ≤ U) (hv : v ∈ extensionNames s (T*Real.log L) U)
    (hp : GridPathShape L T Hmin H s v.1) :
    0 < v.2 ∧ (∀ p ∈ v.2.primeFactors, p < (endState s v.1).w) ∧ (v.2 : ℝ)*v.1.prod ≤ s.E * U := by
  obtain ⟨hj,hpass⟩ := mem_pathProducts.mp (mem_pairNames.mp hv).2
  have he := hp.passed.endState_good_of_ne_nil hp.ne_nil
  have he1 : 1 ≤ (endState s v.1).E := (show (1 : ℝ) ≤ (endState s v.1).w by exact_mod_cast one_le_two.trans he.1).trans he.2
  have hbound := hpass.prod_le (one_le_mul_of_one_le_of_one_le he1 hU)
  have hjbd : (v.2 : ℝ) ≤ (endState s v.1).E * U := by
    simpa only [List.prod_reverse, Nat.prod_primeFactorsList hj, extendLower] using hbound
  refine ⟨Nat.pos_of_ne_zero hj, fun p hv' => hpass.lt_w p (List.mem_reverse.mpr ?_), ?_⟩
  · exact (Nat.mem_primeFactorsList hj).mpr ⟨(Nat.mem_primeFactors.mp hv').1,(Nat.mem_primeFactors.mp hv').2.1⟩
  · rw [endState_E, div_mul_eq_mul_div] at hjbd
    exact (le_div_iff₀ (Nat.cast_pos.mpr hp.passed.prod_pos)).mp hjbd

/-- The input from the replacement theorem may keep the suffix as an ACTUAL list. -/
theorem extension_sum_paths (s : State) (t U : ℝ) (f : List ℕ → ℕ → ℝ) :
    (∑ v ∈ extensionNames s t U, muLength v.1 v.2 * f v.1 v.2) =
      ∑ ps ∈ s.targetPaths t, ∑ qs ∈ (extendLower s U ps).paths, (-1 : ℝ)^qs.length * f ps qs.prod := by
  rw [extensionNames, sum_pairNames]
  apply Finset.sum_congr rfl
  intro ps _
  rw [sum_pathProducts]
  apply Finset.sum_congr rfl
  intro qs hqs
  have hlen := congrArg List.length (mem_paths.mp hqs).eq_reverse_primeFactorsList
  rw [List.length_reverse] at hlen
  simp only [muLength, hlen]

/-- **Literal f-139 signed projection.** `Q` is the size of the new discrepancy forced
by the replacement. The forest and all numeric coefficients are supplied here; the
input needs only the signed sum on the actual extended suffix paths. Suitable root
parameters enter `hshape` directly via `micro_gridPathShape`. For an integer root of
level `M`, take `U=L^k`. The more general inequality allows real levels and rounding.
-/
theorem select_extension_box {s : State} {L T Q U : ℝ} {Hmin H M k : ℕ} (x : ℤ) (hM : 0 < M)
    (hL : 0 < L) (hQ : 0 < Q) (hU : 1 ≤ U) (hcap : s.E ≤ M+1) (hlev : s.E*U ≤ (M : ℝ)*L^k)
    (hshape : ∀ ps ∈ s.targetPaths (T*Real.log L), GridPathShape L T Hmin H s ps)
    (hgain : Q ≤ |∑ ps ∈ s.targetPaths (T*Real.log L), ∑ qs ∈ (extendLower s U ps).paths,
      (-1:ℝ)^qs.length * discrepancy M x ps qs.prod|) :
    ∃ g j b, HasBox (extensionNames s (T*Real.log L) U) muLength M Hmin H k L T Q x g j b := by
  refine select_path_box _ _ _ hM hL hQ hcap ?_ ?_ ?_ ?_
  · exact fun v hv => hshape v.1 (mem_pairNames.mp hv).1
  · intro v hv
    obtain ⟨h1,hcut,hle⟩ := extension_mem hU hv (hshape v.1 (mem_pairNames.mp hv).1)
    exact ⟨h1,hcut,hle.trans hlev⟩
  · intro v _
    simp [muLength, abs_pow]
  · rwa [extension_sum_paths]

end Box8
