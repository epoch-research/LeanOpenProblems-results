import Submission.OddCriticalPaths
import Submission.OddChildren

/-!
# Packing the buffered suffix and the other incidence slots

Only the middle slot in a layer is restricted to the chosen bucket. Its entire
path (including its root, the private representative) is reserved before any
other slot is filled. Further tails use the high *global* fan at that root.
-/

namespace Erdos571.OddCritical
open Finset Function OddBush OddBush.StemPath
noncomputable section
universe u

/-- Repeatedly apply a one-slot fresh selection with an augmented taboo. The
slot pools can differ, including when several slots ask for the same root. -/
private theorem fill {E P V : Type*} [Fintype E] (Q : E → Finset P) (f : P → Finset V) (W : Finset V)
    {a : ℕ} (size : ∀ e p, p ∈ Q e → #(f p) ≤ a)
    (one : ∀ e (U : Finset V), #U ≤ #W + Fintype.card E*a → ∃ p ∈ Q e, Disjoint (f p) U) :
    ∃ s : E → P, (∀ e, s e ∈ Q e) ∧ (∀ e, Disjoint (f (s e)) W) ∧
      Pairwise (fun e g ↦ Disjoint (f (s e)) (f (s g))) := by
  classical
  rcases isEmpty_or_nonempty E with h | hn
  · exact ⟨isEmptyElim,fun e ↦ isEmptyElim e,fun e ↦ isEmptyElim e,fun {e} ↦ isEmptyElim e⟩
  obtain ⟨e₀⟩ := hn
  obtain ⟨p₀,-,-⟩ := one e₀ ∅ (by simp)
  have go (S : Finset E) : ∃ s : E → P, (∀ e ∈ S, s e ∈ Q e ∧ Disjoint (f (s e)) W) ∧
      (S : Set E).PairwiseDisjoint (fun e ↦ f (s e)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ p₀,by simp⟩
    | @insert e S he ih =>
      obtain ⟨s,hs,sep⟩ := ih
      let used := S.biUnion (fun e ↦ f (s e))
      have cap : #(W ∪ used) ≤ #W + Fintype.card E*a := (card_union_le ..).trans (Nat.add_le_add_left
        ((card_biUnion_le_card_mul S _ _ (fun e he ↦ size e _ (hs e he).1)).trans
          (Nat.mul_le_mul_right a S.card_le_univ)) _)
      obtain ⟨p,hp,clear⟩ := one e (W ∪ used) cap
      obtain ⟨cw,cu⟩ := disjoint_union_right.mp clear
      have old (i) (hi : i ∈ S) : update s e p i = s i := update_of_ne (show i ≠ e from fun eq ↦ he (eq ▸ hi)) p s
      refine ⟨update s e p, (forall_mem_insert ..).mpr ⟨by simpa using And.intro hp cw,
        fun i hi ↦ old i hi ▸ hs i hi⟩, ?_⟩
      have oldsep : (S : Set E).PairwiseDisjoint (fun i ↦ f (update s e p i)) := by
        intro i hi k hk ne
        change Disjoint (f (update s e p i)) (f (update s e p k))
        rw [old i hi,old k hk]; exact sep hi hk ne
      rw [coe_insert]; apply oldsep.insert; intro i hi _
      simpa only [update_self,old i hi] using (disjoint_biUnion_right ..).mp cu i hi
  obtain ⟨s,hs,sep⟩ := go univ
  exact ⟨s,fun e ↦ (hs e (mem_univ _)).1, fun e ↦ (hs e (mem_univ _)).2,
    fun {e g} ne ↦ sep (mem_univ _) (mem_univ _) ne⟩

variable {V : Type*} {G : SimpleGraph V}

open Classical in
/-- Old vertices, chosen singleton labels, and the auxiliary hub are taboo. -/
def protectedSet {q : ℕ} (W : Finset V) (b : V) (pick : Fin (q+1) ↪ V) :=
  insert b (W ∪ univ.image pick)

/-- Intermediate forest. `pick 0` is the tooth; `pick a.succ` are the naked
children. `idx` specifies the layer of each *additional* (non-buffered) slot. -/
structure Packed (G : SimpleGraph V) (w : V) (W Y : Finset V) (R : V → V → Prop)
    (r l q : ℕ) {E : Type*} (idx : E → Fin l) where
  pick : Fin (q+1) ↪ V
  neighbor : ∀ i, G.Adj w (pick i)
  pick_fresh : ∀ i, pick i ∉ W
  common : Finset V
  common_sub : common ⊆ Y
  red : ∀ i, ∀ y ∈ common, R (pick i) y
  hub : V
  hub_prefix : ∃ p : StemPath G (r-1), p.root = w ∧ p.tip = hub
  hub_distinct : ∀ i, pick i ≠ hub
  middle : Fin l → StemPath G r
  middle_link : ∀ i, G.Adj (pick 0) (middle i).root
  middle_tip : ∀ i, (middle i).tip ∈ common
  scaffolded : ∀ i, ScaffoldAt G (r-1) w hub (middle i).tip
  buffered : ∀ i, G.Adj hub (middle i).tip
  middle_clear : ∀ i, Disjoint (middle i).vertices (protectedSet W hub pick)
  middle_sep : Pairwise (fun i k ↦ Disjoint (middle i).vertices (middle k).vertices)
  extra : E → StemPath G r
  rooted : ∀ e, (extra e).root = (middle (idx e)).root
  extra_tip : ∀ e, (extra e).tip ∈ common
  extra_clear : ∀ e, Disjoint (extra e).foot (protectedSet W hub pick)
  extra_middle : ∀ e i, Disjoint (extra e).foot (middle i).vertices
  extra_sep : Pairwise (fun e f ↦ Disjoint (extra e).foot (extra f).foot)

open Classical in
/-- Uniform actual-path packing. We choose the scaffold before thinning the
singletons: forbid its penultimate vertex among the rich choices of each row.
This costs at most *one* choice per row and ensures that the limiting bucket
hub is never a true new label, even without a global bipartition hypothesis.
No freshness of the hub from old vertices is imposed (notably when `n=0`). -/
theorem pack (n K η θ wmax l q M : ℕ) :
    ∃ d₀ amp₀ : ℕ, ∀ {d amp : ℕ}, d₀ ≤ d → amp₀ ≤ amp →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V) (W Y : Finset V),
      (∀ x, G.degree x ≤ K*d) → #W ≤ wmax → Y ⊆ OddKernel.gamma G (n+1) w →
      d^(n+1) ≤ η*#Y → (∀ y ∈ Y, d ≤ θ * #((G.neighborFinset w).filter fun x ↦ SP.Rich G (n+2) amp x y)) →
      ∀ {E : Type} [Fintype E] (idx : E → Fin l), Fintype.card E ≤ M →
        Nonempty (Packed G w W Y (SP.Rich G (n+2) amp) (n+1) l q idx) := by
  classical
  let η' := η * (OddChildren.loss K (2*θ))^(q+1)
  let K' := max K (K^n)
  let cap := wmax + (q+1) + 1
  let reserve := cap + l*(n+2)
  let full := reserve + M*(n+1)
  let B := full*((n+1)*K^n) + 1
  let C := η'*K'*(B + (cap+l*(n+2))*(K'+1)) + 1
  let d₀ := max C (2*(2*θ)*(wmax+(q+1)+1) + 2*θ + 1)
  refine ⟨d₀,C*(n+2),?_⟩
  intro d amp large enough V inst G w W Y deg hw reach size degree E instE idx slots
  have cd : C ≤ d := (le_max_left ..).trans large
  have hd₁ : 2*(2*θ)*(wmax+(q+1)+1) + 2*θ + 1 ≤ d := (le_max_right ..).trans large
  have hd : 0 < d := by omega
  obtain ⟨b,scaf,bc⟩ := scaffold w Y n (K*d) deg reach
  let eligible := fun x y ↦ SP.Rich G (n+2) amp x y ∧ x ≠ b y
  have elig (y) (hy : y ∈ Y) : d ≤ 2*θ * #((G.neighborFinset w).filter fun x ↦ eligible x y) := by
    let good := (G.neighborFinset w).filter fun x ↦ eligible x y
    have sub : (G.neighborFinset w).filter (fun x ↦ SP.Rich G (n+2) amp x y) ⊆ insert (b y) good := by
      intro x hx; obtain ⟨hn,hr⟩ := mem_filter.mp hx
      by_cases eq : x = b y
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hn,hr,eq⟩)
    have h := (degree y hy).trans (Nat.mul_le_mul_left θ ((card_le_card sub).trans (card_insert_le ..)))
    change d ≤ 2*θ * #good
    nlinarith only [h,hd₁, Nat.zero_le (2*(2*θ)*(wmax+(q+1)+1))]
  have room : 2*(2*θ)*(#W+(q+1)+1) < d := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right hw _) _))
    omega
  obtain ⟨pick,Z,zy,mass,good⟩ := OddChildren.select_neighbors G w Y W eligible (q+1) room size (deg w) elig
  obtain ⟨F⟩ := make_table (pick 0) Z (n+1) C amp (Nat.succ_pos _) enough (fun y hy ↦ ((good 0).2.2.2 y hy).1)
  let I := F.system b
  have hK : K ≤ K' := le_max_left ..
  have hB : #I.buckets ≤ K'*d^n := calc
    _ ≤ #(Y.image b) := card_le_card (image_subset_image zy)
    _ ≤ (K*d)^n := bc
    _ = K^n*d^n := mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right ..)
  have hs (z) (_ : z ∈ I.buckets) : #(I.tips z) ≤ K'*d := by
    apply (card_le_card (t := G.neighborFinset z) ?_).trans ((deg z).trans (Nat.mul_le_mul_right _ hK))
    intro y hy; obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact (G.mem_neighborFinset _ _).mpr (he ▸ (scaf y (zy hy)).adjacent)
  have cap_ok (z : V) : #(protectedSet W z pick) ≤ cap :=
    (card_insert_le ..).trans (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add hw
      (card_image_le.trans_eq (by simp)))) _)
  obtain ⟨hub,inBuckets,S,sel⟩ := OddBucket.critical_bucket I (fun z ↦ protectedSet W z pick)
    (eta := η') (K := K') (A := B) (w := cap) (m := l) (j := n+2) (Nat.lt_succ_self _) cd mass
    ((deg (pick 0)).trans (Nat.mul_le_mul_right _ hK)) hB F.count hs (fun z _ ↦ cap_ok z) (fun p _ ↦ full_size p)
  let mid := OddChildren.enumerate sel.card_eq
  have hmid (i : Fin l) : mid i ∈ S := OddChildren.enumerate_mem _ i
  have paths (i : Fin l) : mid i ∈ F.paths := sel.subset (hmid i)
  have buck (i : Fin l) : b (mid i).tip = hub := sel.bucket_eq _ (hmid i)
  let banned := protectedSet W hub pick ∪ univ.biUnion (fun i ↦ (mid i).vertices)
  have bound : #banned ≤ reserve := (card_union_le ..).trans (Nat.add_le_add (cap_ok _)
    ((card_biUnion_le_card_mul univ _ (n+2) (fun i _ ↦ full_size (mid i))).trans_eq (by simp)))
  let pools := fun e ↦ I.fan (mid (idx e)).root
  have single (e) (U : Finset V) (hU : #U ≤ #banned + Fintype.card E*(n+1)) :
      ∃ p ∈ pools e, Disjoint p.foot U := by
    have cmp : #U ≤ full := hU.trans (Nat.add_le_add bound (Nat.mul_le_mul_right _ slots))
    have budget : #U * ((n+1)*(K*d)^((n+1)-1)) < B*d^n := calc
      _ ≤ full * ((n+1)*(K*d)^n) := by simpa using Nat.mul_le_mul_right ((n+1)*(K*d)^n) cmp
      _ = (full*((n+1)*K^n))*d^n := by rw [mul_pow]; ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos hd _)
    obtain ⟨p,hp,rooted,clear⟩ := F.fresh b _ U deg (sel.high _ (hmid (idx e))) budget
    exact ⟨p,mem_filter.mpr ⟨hp,rooted⟩,clear⟩
  obtain ⟨tails,ht,clear,sep⟩ := fill pools foot banned (fun _ p _ ↦ p.card_foot.le) single
  obtain ⟨y,hy,hyhub⟩ := mem_image.mp inBuckets
  refine ⟨{
    pick := pick, neighbor := fun i ↦ (good i).1, pick_fresh := fun i ↦ (good i).2.1,
    common := Z, common_sub := zy, red := fun i y hy ↦ ((good i).2.2.2 y hy).1,
    hub := hub, hub_prefix := hyhub ▸ (scaf y (zy hy)).prefix_path,
    hub_distinct := fun i ↦ hyhub ▸ ((good i).2.2.2 y hy).2,
    middle := mid, middle_link := fun i ↦ F.linked _ (paths i), middle_tip := fun i ↦ F.tips _ (paths i),
    scaffolded := fun i ↦ buck i ▸ scaf _ (zy (F.tips _ (paths i))),
    buffered := fun i ↦ buck i ▸ (scaf _ (zy (F.tips _ (paths i)))).adjacent,
    middle_clear := fun i ↦ sel.avoids _ (hmid i),
    middle_sep := fun {i k} ne ↦ sel.disjoint (hmid i) (hmid k) (mid.injective.ne ne),
    extra := tails, rooted := fun e ↦ (mem_filter.mp (ht e)).2,
    extra_tip := fun e ↦ F.tips _ (mem_filter.mp (ht e)).1,
    extra_clear := fun e ↦ (disjoint_union_right.mp (clear e)).1,
    extra_middle := fun e i ↦ (disjoint_biUnion_right ..).mp (disjoint_union_right.mp (clear e)).2 i (mem_univ _),
    extra_sep := sep }⟩

end
end Erdos571.OddCritical
