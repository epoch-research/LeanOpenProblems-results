import Submission.Truncate

/-! Elementary tools for the deletion scales and the associated layers. -/

open SimpleGraph
namespace Erdos74.Disproof

variable {V : Type*}

open Filter in
/-- Choose a divergent function not exceeding `k` on the first `B k` arguments. -/
theorem exists_slow (B : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ k n, n ≤ B k → f n ≤ k := by
  classical
  have h : ∀ n : ℕ, ∃ k, n ≤ max k (B k) := fun n => ⟨n, le_max_left _ _⟩
  let f (n : ℕ) := Nat.find (h n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro k
    let M := (Finset.range k).sup (fun i => max i (B i))
    refine ⟨M+1, fun n hn => ?_⟩
    by_contra! hf
    have hm : max (f n) (B (f n)) ≤ M := Finset.le_sup (f := fun i => max i (B i)) (Finset.mem_range.mpr hf)
    have := Nat.find_spec (h n)
    change n ≤ max (f n) (B (f n)) at this
    omega
  · exact fun k n hn => Nat.find_min' (h n) (hn.trans (le_max_right _ _))

/-- The length of walks to inspect at each scale. -/
def R (i : ℕ) := 100 * (i+2)^4

lemma self_le_R (i : ℕ) : i ≤ R i := by unfold R; ring_nf; omega

noncomputable def ends (F : Finset (Sym2 V)) : Finset V := by
  classical
  exact F.biUnion Sym2.toFinset

lemma card_ends (F : Finset (Sym2 V)) : (ends F).card ≤ F.card*2 := by
  classical
  exact Finset.card_biUnion_le_card_mul F Sym2.toFinset 2 (by
    intro e _
    rw [Sym2.card_toFinset]
    split_ifs <;> decide)

lemma ends_contains {F : Finset (Sym2 V)} {x y : V} (h : s(x,y) ∈ F) : x ∈ ends F := by
  classical
  exact Finset.mem_biUnion.mpr ⟨s(x,y), h, by simp [Sym2.toFinset_mk_eq]⟩

noncomputable def centers (E : ℕ → Finset (Sym2 V)) : ℕ → Finset V := by
  classical
  exact Nat.rec (ends (E 0)) (fun i t => t ∪ ends (E (i+1)))

lemma growing (E : ℕ → Finset (Sym2 V)) : Monotone (centers E) := by
  classical
  apply monotone_nat_of_le_succ
  intro i
  exact Finset.subset_union_left

lemma centers_contains {E : ℕ → Finset (Sym2 V)} {i : ℕ} {x y : V} (h : s(x,y) ∈ E i) : x ∈ centers E i := by
  classical
  cases i with
  | zero => exact ends_contains h
  | succ i => exact Finset.mem_union_right _ (ends_contains h)

lemma card_centers {E : ℕ → Finset (Sym2 V)} (hE : ∀ i, (E i).card ≤ i) (i : ℕ) : (centers E i).card ≤ i*(i+1) := by
  classical
  induction i with
  | zero => exact (card_ends (E 0)).trans (by have := hE 0; omega)
  | succ i ih =>
    calc
      _ ≤ (centers E i).card + (ends (E (i+1))).card := Finset.card_union_le _ _
      _ ≤ i*(i+1)+(i+1)*2 := Nat.add_le_add ih ((card_ends _).trans (Nat.mul_le_mul_right _ (hE _)))
      _ = _ := by ring

lemma radius_budget {E : ℕ → Finset (Sym2 V)} (hE : ∀ i, (E i).card ≤ i) (i : ℕ) :
    (4*(i+1)+4)*((centers E (i+1)).card+1) ≤ R i := by
  calc
    _ ≤ (4*(i+1)+4)*((i+1)*(i+1+1)+1) := by gcongr; exact card_centers hE _
    _ ≤ _ := by unfold R; ring_nf; omega

def walkBall (G : SimpleGraph V) (T : Set V) (r : ℕ) : Set V :=
  {x | ∃ z ∈ T, ∃ p : G.Walk z x, p.length ≤ r}

lemma mem_ball (G : SimpleGraph V) (T : Set V) (r : ℕ) : T ⊆ walkBall G T r :=
  fun x hx => ⟨x,hx,.nil,Nat.zero_le _⟩

lemma walkBall_mono (G : SimpleGraph V) {T U : Set V} {i k : ℕ} (hTU : T ⊆ U) (h : i ≤ k) :
    walkBall G T i ⊆ walkBall G U k := by
  rintro x ⟨c,hc,p,hp⟩
  exact ⟨c,hTU hc,p,hp.trans h⟩

lemma walkBall_step (G : SimpleGraph V) {T U : Set V} {i : ℕ} (hTU : T ⊆ U) {x y : V}
    (hx : x ∈ walkBall G T i) (h : G.Adj x y) : y ∈ walkBall G U (i+1) := by
  obtain ⟨c,hc,p,hp⟩ := hx
  exact ⟨c,hTU hc,p.concat h,by simpa using Nat.add_le_add_right hp 1⟩

lemma residual_bip (G : SimpleGraph V) (A : Set V) (E : ℕ → Finset (Sym2 V))
    (away : ∀ i x, x ∈ A → ∀ y, s(x,y) ∉ E i)
    (heven : ∀ i x (p : (G.deleteEdges ↑(E i)).Walk x x), p.length ≤ R i → Even p.length) :
    (G.induce A).IsBipartite := by
  refine two_colorable_iff_forall_loop_even.mpr (fun (x : A) w => ?_)
  let i := w.length
  let emb : G.induce A →g G.deleteEdges ↑(E i) := ⟨Subtype.val, fun {u v} huv =>
    deleteEdges_adj.mpr ⟨huv,away i _ u.prop _⟩⟩
  simpa using heven i _ (w.map emb) (by simpa using self_le_R i)

end Erdos74.Disproof
