import Submission.Erdos571PathDefs

/-! # Counting injective paths

We count greedy extensions by neighbors outside the entire prefix. In the
opposite direction, after a window is fixed there are at most `D` choices at
each edge traversed outwards from that window.
-/

noncomputable section
namespace Erdos571.PathCount

variable {V : Type*}

private lemma path_snoc {G : SimpleGraph V} {m : ℕ} {p : Seq V m} {v : V}
    (hp : Path G p) (ha : G.Adj (p (Fin.last m)) v) (hf : v ∉ Set.range p) :
    Path G (Fin.Embedding.snoc p hf) := by
  intro i
  induction i using Fin.lastCases with
  | last => simpa [Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_last] using ha
  | cast i => simpa only [← Fin.castSucc_succ, Fin.Embedding.snoc_castSucc] using hp i

variable [Fintype V] (G : SimpleGraph V)

private lemma chains_zero_card : (chains G 0).card = Fintype.card V := by
  classical
  have h : chains G 0 = Finset.univ := by ext w; simp [Path]
  rw [h, Finset.card_univ]
  exact Fintype.card_embedding_eq_of_unique (α := Fin 1)

variable [DecidableRel G.Adj]

open scoped Classical in
private lemma prefix_fiber_lower {m K D : ℕ} (p : Seq V m) (hp : Path G p)
    (hsize : 2 * K * (m + 1) ≤ D) (hdeg : ∀ v, D ≤ K * G.degree v) :
    D ≤ 2 * K * ((chains G (m + 1)).filter (fun w => Fin.Embedding.init w = p)).card := by
  classical
  let A := G.neighborFinset (p (Fin.last m)) \ Finset.univ.map p
  let F := (chains G (m + 1)).filter (fun w => Fin.Embedding.init w = p)
  -- Every unused neighbor occurs as the last vertex of a path in the fiber.
  have hAF : A.card ≤ F.card := by
    apply Finset.card_le_card_of_surjOn (fun w : Seq V (m + 1) => w (Fin.last (m + 1)))
    intro v hv
    obtain ⟨ha, hf⟩ := Finset.mem_sdiff.mp hv
    have hf' : v ∉ Set.range p := fun ⟨i, hi⟩ =>
      hf (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
    refine ⟨Fin.Embedding.snoc p hf', Finset.mem_filter.mpr ⟨mem_chains.mpr ?_,
      Fin.Embedding.init_snoc p hf'⟩, Fin.Embedding.snoc_last⟩
    exact path_snoc hp ((G.mem_neighborFinset _ _).mp ha) hf'
  have hcost : G.degree (p (Fin.last m)) ≤ A.card + (m + 1) := by
    simpa only [A, G.card_neighborFinset_eq_degree, Finset.card_map, Finset.card_univ,
      Fintype.card_fin] using (Finset.card_le_card_sdiff_add_card
        (s := G.neighborFinset (p (Fin.last m))) (t := Finset.univ.map p))
  have hd := (hdeg _).trans (Nat.mul_le_mul_left K hcost)
  rw [Nat.mul_add] at hd
  -- The budget pays for the used vertices without dividing or rounding.
  have hA : D ≤ 2 * K * A.card := by
    rw [Nat.mul_assoc] at hsize ⊢
    omega
  exact hA.trans (Nat.mul_le_mul_left _ hAF)

private lemma chains_succ_lower {m K D : ℕ} (hsize : 2 * K * (m + 1) ≤ D)
    (hdeg : ∀ v, D ≤ K * G.degree v) :
    (chains G m).card * D ≤ (2 * K) * (chains G (m + 1)).card := by
  classical
  have hmap : ∀ w ∈ chains G (m + 1), Fin.Embedding.init w ∈ chains G m :=
    fun w hw => mem_chains.mpr (fun i => (mem_chains.mp hw) i.castSucc)
  calc
    (chains G m).card * D = ∑ _p ∈ chains G m, D := by simp
    _ ≤ ∑ p ∈ chains G m,
        2 * K * ((chains G (m + 1)).filter (fun w => Fin.Embedding.init w = p)).card :=
      Finset.sum_le_sum fun p hp => prefix_fiber_lower G p (mem_chains.mp hp) hsize hdeg
    _ = (2 * K) * (chains G (m + 1)).card := by
      rw [Finset.card_eq_sum_card_fiberwise hmap, Finset.mul_sum]

/-- A degree lower bound gives a scaled greedy lower bound on the number of
injective paths, with no rounding at individual steps. -/
theorem card_chains_lower (n K D : ℕ) (_hK : 1 ≤ K) (hsize : 2 * K * (n + 1) ≤ D)
    (hdeg : ∀ v, D ≤ K * G.degree v) :
    Fintype.card V * D ^ n ≤ (2 * K) ^ n * (chains G n).card := by
  induction n with
  | zero => simp [chains_zero_card]
  | succ m ih =>
    have hm : 2 * K * (m + 1) ≤ D :=
      (Nat.mul_le_mul_left _ (Nat.le_succ (m + 1))).trans hsize
    calc
      Fintype.card V * D ^ (m + 1) = (Fintype.card V * D ^ m) * D := by rw [pow_succ, mul_assoc]
      _ ≤ ((2 * K) ^ m * (chains G m).card) * D := Nat.mul_le_mul_right _ (ih hm)
      _ = (2 * K) ^ m * ((chains G m).card * D) := Nat.mul_assoc _ _ _
      _ ≤ (2 * K) ^ m * ((2 * K) * (chains G (m + 1)).card) :=
        Nat.mul_le_mul_left _ (chains_succ_lower G hm hdeg)
      _ = (2 * K) ^ (m + 1) * (chains G (m + 1)).card := by rw [pow_succ]; ac_rfl

/-- If deleting a tip maps `S` to `T`, and the tip and the trimmed object
recover the original, each fiber injects into the neighbors of its base. -/
private lemma card_le_trim {A B : Type*} {S : Finset A} {T : Finset B} {D : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (trim : A → B) (tip : A → V) (base : B → V)
    (hext : ∀ w z, trim w = trim z → tip w = tip z → w = z)
    (hmem : ∀ w ∈ S, trim w ∈ T ∧ G.Adj (base (trim w)) (tip w)) :
    S.card ≤ D * T.card := by
  classical
  apply Finset.card_le_mul_card_image_of_maps_to (fun w hw => (hmem w hw).1) D
  intro q _
  refine (Finset.card_le_card_of_injOn (t := G.neighborFinset (base q)) tip ?_ ?_).trans (hdeg _)
  · intro w hw
    obtain ⟨hw, hq⟩ := Finset.mem_filter.mp hw
    exact (G.mem_neighborFinset _ _).mpr (hq ▸ (hmem w hw).2)
  · intro w hw z hz htip
    exact hext w z ((Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hz).2.symm) htip

open scoped Classical in
/-- At maximum degree `D`, a prescribed window of `j` edges has at most
`D ^ (n - j)` completions. The window itself is not required to be a path. -/
theorem card_chains_extensions_le {n o j : ℕ} (h : o + j ≤ n) (p : Seq V j)
    {D : ℕ} (hdeg : ∀ v, G.degree v ≤ D) :
    ((chains G n).filter (fun w => seg w o j h = p)).card ≤ D ^ (n - j) := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ n by omega)
  rw [Nat.add_sub_cancel_left]
  induction r generalizing o with
  | zero =>
    obtain rfl : o = 0 := by omega
    rw [pow_zero]
    refine (Finset.card_le_card (t := {p}) ?_).trans_eq (Finset.card_singleton p)
    intro w hw
    have hfull : seg w 0 j h = w := by ext i; simp
    exact Finset.mem_singleton.mpr (hfull.symm.trans (Finset.mem_filter.mp hw).2)
  | succ r ih =>
    rw [pow_succ']
    cases o with
    | zero =>
      -- The fixed window starts at the first vertex; delete the last vertex.
      have h' : 0 + j ≤ j + r := by omega
      refine le_trans ?_ (Nat.mul_le_mul_left D (ih (o := 0) h'))
      apply card_le_trim G hdeg Fin.Embedding.init
        (fun w => w (Fin.last _)) (fun q => q (Fin.last _))
      · intro w z htrim htip
        apply Function.Embedding.ext
        exact Fin.lastCases htip (fun i => DFunLike.congr_fun htrim i)
      · intro w hw
        obtain ⟨hw, hwin⟩ := Finset.mem_filter.mp hw
        have hp := mem_chains.mp hw
        exact ⟨Finset.mem_filter.mpr ⟨mem_chains.mpr (fun i => hp i.castSucc), hwin⟩,
          hp (Fin.last (j + r))⟩
    | succ o =>
      -- There is an edge to the left of the fixed window; delete the first vertex.
      have h' : o + j ≤ j + r := by omega
      refine le_trans ?_ (Nat.mul_le_mul_left D (ih (o := o) h'))
      apply card_le_trim G hdeg Fin.Embedding.tail (fun w => w 0) (fun q => q 0)
      · intro w z htrim htip
        apply Function.Embedding.ext
        exact Fin.cases htip (fun i => DFunLike.congr_fun htrim i)
      · intro w hw
        obtain ⟨hw, hwin⟩ := Finset.mem_filter.mp hw
        have hp := mem_chains.mp hw
        refine ⟨Finset.mem_filter.mpr ⟨mem_chains.mpr (fun i => hp i.succ), ?_⟩, (hp 0).symm⟩
        refine Eq.trans ?_ hwin
        apply Function.Embedding.ext
        intro i
        apply congrArg w
        apply Fin.ext
        change o + i.val + 1 = (o + 1) + i.val
        omega

end Erdos571.PathCount
