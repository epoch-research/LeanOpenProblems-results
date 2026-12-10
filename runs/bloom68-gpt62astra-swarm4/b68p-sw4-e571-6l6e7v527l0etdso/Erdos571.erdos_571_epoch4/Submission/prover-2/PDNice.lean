import Submission.PDWalk

/-!
# From scarce heavy paths to tagged families

The only combinatorial input beyond elementary path counting is `PDHeavyBound`.
Thresholds for all lengths are chosen *before* the host graph. `pdAdmissible` tests
all shorter positive-length intervals; `pdGood` also caps the fiber at the current
length. The density loss is charged to a shortest interval that is not good.
-/

namespace Erdos571

/-- Members of `A` whose ordered endpoint fiber in `A` exceeds `b`. -/
noncomputable def pdHeavy {V : Type*} [Fintype V] {j : ℕ} (b : ℕ)
    (A : Finset (PDW V j)) : Finset (PDW V j) :=
  A.filter fun w ↦ b < (pdFib A (w 0) (w (Fin.last j))).card

/-- Bound on the number of distinct segments at each proper interval, with its two
endpoints pinned. The cardinal is taken *after* imaging, not in the parent family. -/
def PDProperBound {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (A : Finset (PDW V j)) (B : ℕ) : Prop :=
  ∀ (i k : ℕ), 1 ≤ k → k < j → ∀ h : i+k ≤ j, ∀ u v : V,
    (pdFib (A.image (fun w ↦ pdSeg w i k h)) u v).card ≤ B

/-- Uniform estimate for heavy paths in arbitrary admissible test families. The host
condition `ok` can in particular express exclusion of a fixed graph. -/
def PDHeavyBound (ok : ∀ n, SimpleGraph (Fin n) → Prop) (K L : ℕ) : Prop :=
  ∀ j, 2 ≤ j → j ≤ L → ∀ B M : ℕ, 0 < B → 0 < M → ∃ b d0 : ℕ,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ),
      d0 ≤ d → ok n G → (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) →
      ∀ A : Finset (PDW (Fin n) j), A ⊆ pdPaths G j → PDProperBound A B →
        M * (pdHeavy b A).card ≤ n*d^j

/-- Fixed endpoints and a single common bound for the two kinds of collision used
in packing. -/
structure PDTagged {n : ℕ} (G : SimpleGraph (Fin n)) (L d B C : ℕ) (x y : Fin n)
    (S : Finset (PDW (Fin n) (L+2))) : Prop where
  ne : x ≠ y
  paths : S ⊆ pdPaths G (L+2)
  ends : ∀ w ∈ S, w 0 = x ∧ w (Fin.last (L+2)) = y
  dense : d^(L+2) ≤ n*C*S.card
  pin : ∀ (i : ℕ), 2 ≤ i → ∀ hi : i ≤ L, ∀ v : Fin n,
    (S.filter (fun w ↦ w ⟨i, by omega⟩ = v)).card ≤ B
  pair : ∀ a b : Fin n,
    (S.filter (fun w ↦ w ⟨1, by omega⟩ = a ∧ w ⟨L+1, by omega⟩ = b)).card ≤ B

section Segments

variable {V : Type*} [Fintype V]

private noncomputable def pdAdmitFrom (G : SimpleGraph V) (j : ℕ)
    (lower : ∀ k < j, Finset (PDW V k)) : Finset (PDW V j) := by
  classical
  exact (pdPaths G j).filter fun w ↦ ∀ (i k : ℕ), 1 ≤ k → ∀ hk : k < j,
    ∀ h : i+k ≤ j, pdSeg w i k h ∈ lower k hk

private noncomputable def pdLight {j : ℕ} (b : ℕ) (A : Finset (PDW V j)) : Finset (PDW V j) :=
  A.filter fun w ↦ (pdFib A (w 0) (w (Fin.last j))).card ≤ b

/-- Recursive good-path sets for a schedule `t` of thresholds. -/
noncomputable def pdGood (G : SimpleGraph V) (t : ℕ → ℕ) (j : ℕ) : Finset (PDW V j) :=
  pdLight (t j) (pdAdmitFrom G j (fun k _hk ↦ pdGood G t k))
termination_by j

/-- Admissible paths need not be good at their own length. -/
noncomputable def pdAdmissible (G : SimpleGraph V) (t : ℕ → ℕ) (j : ℕ) : Finset (PDW V j) :=
  pdAdmitFrom G j (fun k _ ↦ pdGood G t k)

@[simp] theorem mem_pdAdmissible {G : SimpleGraph V} {t : ℕ → ℕ} {j : ℕ} {w : PDW V j} :
    w ∈ pdAdmissible G t j ↔ w ∈ pdPaths G j ∧ ∀ (i k : ℕ), 1 ≤ k → k < j →
      ∀ h : i+k ≤ j, pdSeg w i k h ∈ pdGood G t k := by
  simp only [pdAdmissible, pdAdmitFrom, Finset.mem_filter]

@[simp] theorem mem_pdGood {G : SimpleGraph V} {t : ℕ → ℕ} {j : ℕ} {w : PDW V j} :
    w ∈ pdGood G t j ↔ w ∈ pdAdmissible G t j ∧
      (pdFib (pdAdmissible G t j) (w 0) (w (Fin.last j))).card ≤ t j := by
  rw [pdGood]
  exact Finset.mem_filter

theorem card_pdFib_good_le (G : SimpleGraph V) (t : ℕ → ℕ) (j : ℕ) (u v : V) :
    (pdFib (pdGood G t j) u v).card ≤ t j := by
  by_cases h : (pdFib (pdAdmissible G t j) u v).card ≤ t j
  · exact (Finset.card_le_card (pdFib_mono (fun _ hw ↦ (mem_pdGood.mp hw).1) u v)).trans h
  · have he : pdFib (pdGood G t j) u v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hw, hu, hv⟩ := mem_pdFib.mp hw
      exact h (hu ▸ hv ▸ (mem_pdGood.mp hw).2)
    simp [he]

private theorem pdAdmissible_proper [DecidableEq V] (G : SimpleGraph V) {t : ℕ → ℕ}
    (ht : Monotone t) (j : ℕ) : PDProperBound (pdAdmissible G t (j+1)) (t j) := by
  intro i k hk hkj h u v
  apply le_trans (Finset.card_le_card (pdFib_mono (B := pdGood G t k) ?_ u v))
  · exact (card_pdFib_good_le G t k u v).trans (ht (by omega))
  · intro s hs
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
    exact (mem_pdAdmissible.mp hw).2 _ _ hk hkj h

/-- Full simple paths all of whose positive lengths `≤ L` have good segments. -/
noncomputable def pdNicePaths (G : SimpleGraph V) (t : ℕ → ℕ) (L : ℕ) :
    Finset (PDW V (L+2)) := by
  classical
  exact (pdPaths G (L+2)).filter fun w ↦ ∀ (i j : ℕ), 1 ≤ j → j ≤ L →
    ∀ h : i+j ≤ L+2, pdSeg w i j h ∈ pdGood G t j

@[simp] theorem mem_pdNicePaths {G : SimpleGraph V} {t : ℕ → ℕ} {L : ℕ} {w : PDW V (L+2)} :
    w ∈ pdNicePaths G t L ↔ w ∈ pdPaths G (L+2) ∧ ∀ (i j : ℕ), 1 ≤ j → j ≤ L →
      ∀ h : i+j ≤ L+2, pdSeg w i j h ∈ pdGood G t j := by
  classical
  exact Finset.mem_filter

end Segments

section Thresholds

variable {ok : ∀ n, SimpleGraph (Fin n) → Prop} {K L M : ℕ}

/-- A totalized choice of a next threshold lets the schedule be ordinary primitive
recursion. The implication is deliberately vacuous outside the lengths of interest. -/
private theorem pd_next (heavy : PDHeavyBound ok K L) (hM : 0 < M) (j B : ℕ) :
    ∃ b d0 : ℕ, B ≤ b ∧ (2 ≤ j → j ≤ L → 0 < B →
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ),
        d0 ≤ d → ok n G → (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) →
        ∀ A : Finset (PDW (Fin n) j), A ⊆ pdPaths G j → PDProperBound A B →
          M * (pdHeavy b A).card ≤ n*d^j) := by
  by_cases h : 2 ≤ j ∧ j ≤ L ∧ 0 < B
  · obtain ⟨b, d0, hb⟩ := heavy j h.1 h.2.1 B M h.2.2 hM
    refine ⟨max B b, d0, le_max_left .., ?_⟩
    intro _ _ _ n G inst d hd hok hlo hhi A hA hf
    apply le_trans _ (hb n G d hd hok hlo hhi A hA hf)
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro w hw
    obtain ⟨hw, hbig⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hw, lt_of_le_of_lt (le_max_right ..) hbig⟩
  · exact ⟨B, 0, le_rfl, fun h1 h2 h3 ↦ (h ⟨h1,h2,h3⟩).elim⟩

private theorem pd_schedule (heavy : PDHeavyBound ok K L) (hM : 0 < M) :
    ∃ (t : ℕ → ℕ) (D : ℕ), t 0 = 1 ∧ Monotone t ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ),
        D ≤ d → ok n G → (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) →
        ∀ j, 2 ≤ j → j ≤ L → M * (pdHeavy (t j) (pdAdmissible G t j)).card ≤ n*d^j := by
  choose b D hb hD using pd_next heavy hM
  let t : ℕ → ℕ := Nat.rec 1 (fun j prev ↦ b (j+1) prev)
  have ht : Monotone t := monotone_nat_of_le_succ (fun j ↦ hb (j+1) (t j))
  let cutoff := (Finset.range (L+1)).sup (fun j ↦ D (j+1) (t j))
  refine ⟨t, cutoff, rfl, ht, ?_⟩
  intro n G inst d hd hok hlo hhi j hj hjL
  cases j with
  | zero => omega
  | succ j =>
    have hpos : 0 < t j := show 1 ≤ t j from ht (Nat.zero_le j)
    have hcut : D (j+1) (t j) ≤ cutoff := Finset.le_sup (f := fun j ↦ D (j+1) (t j))
      (Finset.mem_range.mpr (by omega))
    exact hD (j+1) (t j) hj hjL hpos n G d (hcut.trans hd) hok hlo hhi _
      (fun _ hw ↦ (mem_pdAdmissible.mp hw).1) (pdAdmissible_proper G ht j)

end Thresholds

section Counting

/-- A nongood interval of least length is admissible but heavy. Equivalently,
avoiding all heavy intervals of lengths `2,...,L` suffices. Length one is automatic. -/
private theorem pd_nice_of_no_heavy {V : Type*} [Fintype V] {G : SimpleGraph V}
    {t : ℕ → ℕ} {L : ℕ} {w : PDW V (L+2)} (hw : w ∈ pdPaths G (L+2)) (ht1 : 1 ≤ t 1)
    (hno : ∀ (i j : ℕ) (h : i+j ≤ L+2), 2 ≤ j → j ≤ L →
      pdSeg w i j h ∉ pdHeavy (t j) (pdAdmissible G t j)) : w ∈ pdNicePaths G t L := by
  apply mem_pdNicePaths.mpr ⟨hw, ?_⟩
  intro i j
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    intro hj hjL hij
    have ha : pdSeg w i j hij ∈ pdAdmissible G t j := by
      apply mem_pdAdmissible.mpr ⟨pdSeg_mem_paths hw i j hij, ?_⟩
      intro a k hk hkj hak
      rw [pdSeg_pdSeg]
      exact ih k hkj (i+a) hk (by omega) (by omega)
    apply mem_pdGood.mpr ⟨ha, ?_⟩
    by_cases h1 : j = 1
    · subst j
      exact (card_pdFib_one_le ..).trans ht1
    · exact le_of_not_gt fun hbig ↦ hno i j hij (by omega) hjL (Finset.mem_filter.mpr ⟨ha,hbig⟩)

/-- Indexing by a rectangle avoids any dependencies in the union bound. Off-triangle
indices contribute the empty set. -/
private abbrev PDInterval (L : ℕ) := Fin (L+3) × Fin (L+1)

private noncomputable def pdBadInterval {n : ℕ} (G : SimpleGraph (Fin n))
    (t : ℕ → ℕ) (L : ℕ) (p : PDInterval L) : Finset (PDW (Fin n) (L+2)) :=
  if h : 2 ≤ p.2.val ∧ p.1.val + p.2.val ≤ L+2 then
    (pdWalks G (L+2)).filter fun w ↦ pdSeg w p.1.val p.2.val h.2 ∈
      pdHeavy (t p.2.val) (pdAdmissible G t p.2.val)
  else ∅

private theorem pd_discarded_subset {n L : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ → ℕ)
    (ht1 : 1 ≤ t 1) : pdPaths G (L+2) \ pdNicePaths G t L ⊆
      Finset.univ.biUnion (pdBadInterval G t L) := by
  intro w hw
  obtain ⟨hw, hn⟩ := Finset.mem_sdiff.mp hw
  by_contra hnot
  apply hn (pd_nice_of_no_heavy hw ht1 ?_)
  intro i j h hj hjL hbad
  apply hnot
  let p : PDInterval L := (⟨i, by omega⟩, ⟨j, by omega⟩)
  apply Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, ?_⟩
  rw [pdBadInterval, dif_pos (show 2 ≤ p.2.val ∧ p.1.val+p.2.val ≤ L+2 from ⟨hj,h⟩)]
  exact Finset.mem_filter.mpr ⟨(mem_pdPaths.mp hw).1,hbad⟩

private theorem pd_bad_interval_mul_le {n K L d M : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (t : ℕ → ℕ) (hhi : ∀ v, G.degree v ≤ K*d)
    (hh : ∀ j, 2 ≤ j → j ≤ L → M * (pdHeavy (t j) (pdAdmissible G t j)).card ≤ n*d^j)
    (p : PDInterval L) : M * (pdBadInterval G t L p).card ≤ (K+1)^(L+2) * (n*d^(L+2)) := by
  by_cases h : 2 ≤ p.2.val ∧ p.1.val + p.2.val ≤ L+2
  · rw [pdBadInterval, dif_pos h]
    let j := p.2.val
    let k := L+2
    have hjL : j ≤ L := by have := p.2.isLt; dsimp [j]; omega
    have hjk : j ≤ k := by dsimp [k]; omega
    let S := pdHeavy (t j) (pdAdmissible G t j)
    calc
      _ ≤ M * (S.card * (K*d)^(k-j)) :=
        Nat.mul_le_mul_left M (card_pdWalks_seg_le hhi p.1.val j h.2 S)
      _ = (M*S.card) * (K*d)^(k-j) := (Nat.mul_assoc ..).symm
      _ ≤ (n*d^j) * (K*d)^(k-j) := Nat.mul_le_mul_right _ (hh j h.1 hjL)
      _ = K^(k-j) * (n * (d^j * d^(k-j))) := by rw [mul_pow]; ring
      _ = K^(k-j) * (n*d^k) := by rw [← pow_add, Nat.add_sub_of_le hjk]
      _ ≤ (K+1)^k * (n*d^k) := Nat.mul_le_mul_right _
        ((Nat.pow_le_pow_left (Nat.le_succ K) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  · simp [pdBadInterval, h]

private theorem pd_discarded_mul_le {n K L d M : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (t : ℕ → ℕ) (ht1 : 1 ≤ t 1) (hhi : ∀ v, G.degree v ≤ K*d)
    (hh : ∀ j, 2 ≤ j → j ≤ L → M * (pdHeavy (t j) (pdAdmissible G t j)).card ≤ n*d^j) :
    M * (pdPaths G (L+2) \ pdNicePaths G t L).card ≤
      ((L+3)*(L+1)*(K+1)^(L+2)) * (n*d^(L+2)) := by
  let E := pdBadInterval G t L
  calc
    _ ≤ M * (Finset.univ.biUnion E).card := Nat.mul_le_mul_left _
      (Finset.card_le_card (pd_discarded_subset G t ht1))
    _ ≤ M * ∑ p, (E p).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ p, M * (E p).card := Finset.mul_sum ..
    _ ≤ ∑ _p : PDInterval L, (K+1)^(L+2) * (n*d^(L+2)) :=
      Finset.sum_le_sum fun p _ ↦ pd_bad_interval_mul_le G t hhi hh p
    _ = _ := by simp [PDInterval, Nat.mul_assoc]

/-- The schedule is uniform in the host. At most `n*d^(L+2)/4^L` full paths are
lost, and at least `n*d^(L+2)/(2*2^(L+2))` nice paths survive (division-free). -/
theorem pd_nice_supply {ok : ∀ n, SimpleGraph (Fin n) → Prop} {K L : ℕ}
    (heavy : PDHeavyBound ok K L) : ∃ (t : ℕ → ℕ) (d0 : ℕ), t 0 = 1 ∧ Monotone t ∧
      0 < d0 ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ),
      d0 ≤ d → ok n G → (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) →
      4^L * (pdPaths G (L+2) \ pdNicePaths G t L).card ≤ n*d^(L+2) ∧
      n*d^(L+2) ≤ (2*2^(L+2)) * (pdNicePaths G t L).card := by
  let k := L+2
  let R := (L+3)*(L+1)*(K+1)^k
  let Q := max (4^L) (2*2^k)
  have hR : 0 < R := by dsimp [R]; positivity
  have hQ : 0 < Q := lt_of_lt_of_le (by positivity : 0 < 4^L) (le_max_left ..)
  obtain ⟨t, D, ht0, ht, hs⟩ := pd_schedule heavy (Nat.mul_pos hR hQ)
  have ht1 : 1 ≤ t 1 := ht0.symm.le.trans (ht (Nat.zero_le 1))
  refine ⟨t, max D (2*(k+1)), ht0, ht, lt_of_lt_of_le (by positivity) (le_max_right ..), ?_⟩
  intro n G inst d hd hok hlo hhi
  let A := pdNicePaths G t L
  let Z := pdPaths G k \ A
  have hdisc : (R*Q)*Z.card ≤ R*(n*d^k) :=
    pd_discarded_mul_le G t ht1 hhi (hs n G d ((le_max_left ..).trans hd) hok hlo hhi)
  have hsmall : Q*Z.card ≤ n*d^k := Nat.le_of_mul_le_mul_left (by rwa [← Nat.mul_assoc]) hR
  refine ⟨(Nat.mul_le_mul_right Z.card (le_max_left ..)).trans hsmall, ?_⟩
  have hsmall' : 2*(2^k*Z.card) ≤ n*d^k := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right Z.card (le_max_right ..)).trans hsmall
  have hpaths : n*d^k ≤ 2^k*(pdPaths G k).card := by
    simpa only [Fintype.card_fin] using card_pdPaths_lower hlo k ((le_max_right ..).trans hd)
  have hparts : (pdPaths G k).card ≤ Z.card + A.card := Finset.card_le_card_sdiff_add_card
  have htotal := hpaths.trans (Nat.mul_le_mul_left (2^k) hparts)
  rw [Nat.mul_add] at htotal
  change n*d^k ≤ (2*2^k)*A.card
  rw [Nat.mul_assoc]
  omega

end Counting

section Endpoints

/-- A segment image of the full nice family has the uniform good-path fiber bound. -/
theorem card_pdFib_nice_seg_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (t : ℕ → ℕ) (L i j : ℕ) (hj : 1 ≤ j) (hjL : j ≤ L) (h : i+j ≤ L+2) (u v : V) :
    (pdFib ((pdNicePaths G t L).image (fun w ↦ pdSeg w i j h)) u v).card ≤ t j := by
  apply le_trans (Finset.card_le_card (pdFib_mono (B := pdGood G t j) ?_ u v))
  · exact card_pdFib_good_le G t j u v
  · intro s hs
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
    exact (mem_pdNicePaths.mp hw).2 _ _ hj hjL h

/-- Stronger fixed-endpoint form: the family may be taken to be the *entire*
endpoint fiber of the nice full paths. The square comes only from cutting at a
pinned inner position; the ordered middle endpoint pair actually costs `t L`. -/
theorem pd_nice_fiber_of_heavy {ok : ∀ n, SimpleGraph (Fin n) → Prop} {K L : ℕ}
    (hL : 0 < L) (heavy : PDHeavyBound ok K L) : ∃ (t : ℕ → ℕ) (d0 : ℕ),
    t 0 = 1 ∧ Monotone t ∧ 0 < d0 ∧ ∀ (n : ℕ), 0 < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ),
      d0 ≤ d → ok n G → (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) →
      ∃ x y : Fin n, PDTagged G L d ((t L)^2) (2*2^(L+2)) x y (pdFib (pdNicePaths G t L) x y) := by
  obtain ⟨t, d0, ht0, ht, hd0, supply⟩ := pd_nice_supply heavy
  refine ⟨t, d0, ht0, ht, hd0, ?_⟩
  intro n hn G inst d hd hok hlo hhi
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let A := pdNicePaths G t L
  let C := 2*2^(L+2)
  obtain ⟨x, y, havg⟩ := exists_card_le_pdFib A
  let S := pdFib A x y
  have havg' : A.card ≤ n^2 * S.card := by simpa only [Fintype.card_fin] using havg
  have dense : d^(L+2) ≤ n*C*S.card := by
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      n*d^(L+2) ≤ C*A.card := (supply n G d hd hok hlo hhi).2
      _ ≤ C*(n^2*S.card) := Nat.mul_le_mul_left _ havg'
      _ = n*(n*C*S.card) := by ring
  have paths : S ⊆ pdPaths G (L+2) := fun _ hw ↦ (mem_pdNicePaths.mp (mem_pdFib.mp hw).1).1
  have ends : ∀ w ∈ S, w 0 = x ∧ w (Fin.last (L+2)) = y := fun _ hw ↦ (mem_pdFib.mp hw).2
  have hS : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left
    ((Nat.pow_pos (hd0.trans_le hd)).trans_le dense))
  refine ⟨x, y, ?_, paths, ends, dense, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hS
    obtain ⟨hx, hy⟩ := ends w hw
    intro hxy
    have he := (mem_pdPaths.mp (paths hw)).2 (hx.trans (hxy.trans hy.symm))
    have hh := congrArg Fin.val he
    simp at hh
  · intro i hi hiL v
    apply (card_pdFib_pin_le A i (by omega) x y v).trans
    rw [pow_two]
    exact Nat.mul_le_mul
      ((card_pdFib_nice_seg_le G t L 0 i (by omega) hiL (by omega) x v).trans (ht hiL))
      ((card_pdFib_nice_seg_le G t L i (L+2-i) (by omega) (by omega) (by omega) v y).trans
        (ht (by omega)))
  · intro a b
    apply (card_pdFib_inner_pair_le A x y a b).trans
    apply (card_pdFib_nice_seg_le G t L 1 L hL le_rfl (by omega) a b).trans
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (ht0.symm.le.trans (ht (Nat.zero_le L)))

/-- Graph-independent constants for tagged almost-regular path families. A nonempty
host is necessary to select `x,y`: the degree conditions alone are vacuous on `Fin 0`. -/
theorem pd_nice_of_heavy {ok : ∀ n, SimpleGraph (Fin n) → Prop} {K L : ℕ}
    (hL : 0 < L) (heavy : PDHeavyBound ok K L) :
    ∃ B d0 C : ℕ, 0 < B ∧ 0 < d0 ∧ 0 < C ∧ ∀ (n : ℕ), 0 < n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ),
      d0 ≤ d → ok n G → (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) →
      ∃ (x y : Fin n) (S : Finset (PDW (Fin n) (L+2))), PDTagged G L d B C x y S := by
  obtain ⟨t, d0, ht0, ht, hd0, hf⟩ := pd_nice_fiber_of_heavy hL heavy
  have htL : 0 < t L := ht0.symm.le.trans (ht (Nat.zero_le L))
  refine ⟨(t L)^2, d0, 2*2^(L+2), Nat.pow_pos htL, hd0, by positivity, ?_⟩
  intro n hn G inst d hd hok hlo hhi
  obtain ⟨x, y, hxy⟩ := hf n hn G d hd hok hlo hhi
  exact ⟨x, y, _, hxy⟩

end Endpoints

end Erdos571
