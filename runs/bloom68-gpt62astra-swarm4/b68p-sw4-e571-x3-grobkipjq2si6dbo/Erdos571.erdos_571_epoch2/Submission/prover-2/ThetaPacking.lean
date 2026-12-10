import Submission.Trace

/-! ## Bounded packing and counting clean paths with prescribed ends -/

open SimpleGraph Finset
open scoped Classical

namespace Erdos571.PathCount

variable {V : Type*} {G : SimpleGraph V} {a b k : ℕ}

/-- A rich pair can be joined by a path avoiding any specified small set of internal vertices. -/
def Rich (G : SimpleGraph V) (B k : ℕ) (x y : V) : Prop :=
  ∀ s : Finset V, s.card ≤ B → ∃ p : Trace G k,
    Function.Injective p.atPos ∧ first p = x ∧ last p = y ∧
    ∀ i : Fin (k+1), 0 < i.val → i.val < k → p i ∉ s

lemma Rich.symm {B} {x y : V} (h : Rich G B k x y) : Rich G B k y x := by
  intro s hs
  obtain ⟨p,hp,hx,hy,ha⟩ := h s hs
  refine ⟨rev p, ?_, by rw [first_rev, hy], ?_, ?_⟩
  · intro i j he
    have := congrArg Fin.val (hp he)
    simp at this; apply Fin.ext; omega
  · simpa [last,first,Fin.last] using hx
  · intro i hi hk
    exact ha ⟨k-i.val, by omega⟩ (by change 0 < k-i.val; omega) (by change k-i.val < k; omega)

/-- A path with no rich consecutive segment of length at least two. -/
def Clean (B : ℕ) (p : Trace G k) : Prop :=
  Function.Injective p.atPos ∧ ∀ (i q : ℕ) (hq : i+q ≤ k), 2 ≤ q →
    ¬ Rich G B q (p ⟨i,by omega⟩) (p ⟨i+q,by omega⟩)

lemma Clean.seg {B} {p : Trace G k} (h : Clean B p) (a b) (hab : a+b ≤ k) : Clean B (seg p a b hab) := by
  constructor
  · intro i j h'
    have := congrArg Fin.val (h.1 h'); simp at this; exact Fin.ext this
  · intro i q hiq hq; simp only [seg_apply]
    simpa [Nat.add_assoc] using h.2 (a+i) q (by omega) hq

abbrev Ends (G : SimpleGraph V) (k : ℕ) (x y : V) := {p : Trace G k // first p=x ∧ last p=y}
abbrev CleanEnds (G : SimpleGraph V) (k B : ℕ) (x y : V) :=
  {p : Trace G k // first p=x ∧ last p=y ∧ Clean B p}

/-- The original trace is determined by the two adjacent pieces obtained by splitting at one vertex. -/
lemma split_injective (G : SimpleGraph V) {k} (i : Fin (k+1)) :
    Function.Injective (fun p : Trace G k => (seg p 0 i.val (by omega),seg p i.val (k-i.val) (by omega))) := by
  intro p q h
  ext t
  rcases le_or_gt t.val i.val with ht|ht
  · exact apply_eq_of_seg_eq (by omega) (congrArg Prod.fst h) t (by omega) (by omega)
  · exact apply_eq_of_seg_eq (by omega) (congrArg Prod.snd h) t (by omega) (by omega)

lemma filter_hit_card_le [Fintype V] (B : ℕ) (x y z : V) (i : Fin (k+1)) :
    #{p : CleanEnds G k B x y | p.val i=z} ≤
      Fintype.card (CleanEnds G i.val B x z)*Fintype.card (CleanEnds G (k-i.val) B z y) := by
  classical
  let T := {p : CleanEnds G k B x y // p.val i=z}
  let f : T → CleanEnds G i.val B x z × CleanEnds G (k-i.val) B z y :=
    fun p => (⟨seg p.val.val 0 i.val (by omega), by
                exact ⟨by simpa [first_seg, first] using p.val.prop.1,
                  by simpa [last_seg] using p.prop, p.val.prop.2.2.seg ..⟩⟩,
              ⟨seg p.val.val i.val (k-i.val) (by omega), by
                refine ⟨by simpa [first_seg] using p.prop, ?_, p.val.prop.2.2.seg ..⟩
                rw [last_seg]; convert p.val.prop.2.1 using 2; congr 1; omega⟩)
  have hf : Function.Injective f := by
    intro p q he
    apply Subtype.ext; apply Subtype.ext
    apply split_injective G i; apply Prod.ext
    · exact congrArg (fun z => z.1.val) he
    · exact congrArg (fun z => z.2.val) he
  rw [←Fintype.card_prod]
  simpa only [T, Fintype.card_subtype] using Fintype.card_le_of_injective f hf

section
variable (B : ℕ)

def pathCap : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+2) * (B+1) * (pathCap n)^2
lemma pathCap_pos (k : ℕ) : 0 < pathCap B k := by induction k <;> simp [pathCap, *]
lemma pathCap_mono : Monotone (pathCap B) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [pathCap]
  have := pathCap_pos B k
  have h : 0 < (k+2)*(B+1) := by positivity
  nlinarith [Nat.mul_le_mul_right ((pathCap B k)^2) h]
end

lemma clean_ends_card_le [Fintype V] (k B : ℕ) (x y : V) :
    Fintype.card (CleanEnds G k B x y) ≤ pathCap B k := by
  classical
  induction k using Nat.strong_induction_on generalizing x y with
  | h k ih =>
    by_cases hk : k ≤ 1
    · have hp : Subsingleton (CleanEnds G k B x y) := by
        constructor
        intro p q
        apply Subtype.ext; ext i
        rcases eq_or_ne i 0 with rfl|h0
        · exact p.prop.1.trans q.prop.1.symm
        · have hz : i.val ≠ 0 := fun e => h0 (Fin.ext e)
          obtain rfl : i=Fin.last k := Fin.ext (by simp; omega)
          exact p.prop.2.1.trans q.prop.2.1.symm
      exact (Fintype.card_le_one_iff.mpr hp.allEq).trans (pathCap_pos ..)
    by_cases hex : Nonempty (CleanEnds G k B x y)
    swap
    · have : IsEmpty (CleanEnds G k B x y) := not_nonempty_iff.mp hex; simp
    obtain ⟨p⟩ := hex
    have hnot : ¬Rich G B k x y := by
      have := p.prop.2.2.2 0 k (by omega) (by omega)
      simp only [zero_add] at this
      change ¬Rich G B k (first p.val) (last p.val) at this
      simpa only [p.prop.1,p.prop.2.1] using this
    unfold Rich at hnot
    push Not at hnot
    obtain ⟨Y,hY,hY'⟩ := hnot
    let I := {i : Fin (k+1) | 0 < i.val ∧ i.val < k}.toFinset
    let F (z : V) (i : Fin (k+1)) := univ.filter (fun p : CleanEnds G k B x y => p.val i=z)
    have hcov : (univ : Finset (CleanEnds G k B x y)) ⊆ Y.biUnion (fun z => I.biUnion (F z)) := by
      intro q hq
      obtain ⟨i,hi₁,hi₂,hinq⟩ := hY' q.val q.prop.2.2.1 q.prop.1 q.prop.2.1
      exact mem_biUnion.mpr ⟨_,hinq,mem_biUnion.mpr ⟨i,by change i ∈ {z | 0 < (z : Fin (k+1)).val ∧ z.val < k}.toFinset; exact Set.mem_toFinset.mpr ⟨hi₁,hi₂⟩,by simp [F]⟩⟩
    have hF (z : V) {i : Fin (k+1)} (hi : i∈I) : (F z i).card ≤ (pathCap B (k-1))^2 := by
      have ⟨hi₁,hi₂⟩ : 0 < i.val ∧ i.val < k := by
        exact (Set.mem_toFinset (s := {i : Fin (k+1) | 0 < i.val ∧ i.val < k})).mp hi
      apply (filter_hit_card_le B x y z i).trans
      rw [sq]
      exact Nat.mul_le_mul ((ih _ hi₂ _ _).trans (pathCap_mono _ (by omega)))
        ((ih _ (by omega : k-i.val < k) _ _).trans (pathCap_mono _ (by omega)))
    have h : #univ ≤ Y.card*I.card*(pathCap B (k-1))^2 := calc
      #(univ : Finset (CleanEnds G k B x y)) ≤ _ := card_le_card hcov
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _ ∈ Y, I.card*(pathCap B (k-1))^2 := by
        apply sum_le_sum; intro z _
        calc _ ≤ _ := card_biUnion_le
             _ ≤ ∑ _ ∈ I, (pathCap B (k-1))^2 := sum_le_sum fun i hi => hF z hi
             _ = _ := by simp
      _ = _ := by simp [mul_assoc]
    obtain ⟨j, rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
    simp only [card_univ, Nat.add_sub_cancel] at h
    apply h.trans
    simp only [pathCap]
    apply Nat.mul_le_mul_right
    have := card_le_univ I
    simp only [Fintype.card_fin] at this
    nlinarith [Nat.mul_le_mul hY this]


lemma looptrace_card_le [Fintype V] [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    (k : ℕ) (hk : 0 < k) :
    #{p : Trace G k | first p=last p} ≤ Fintype.card V * D^(k-1) := by
  classical
  let T := {p : Trace G k // first p=last p}
  let f : T → Σ x : V, {p : Starts G k x // p.val (Fin.last k)=x} := fun p =>
    ⟨first p.val, ⟨p.val, rfl⟩, p.prop.symm⟩
  have hf : Function.Injective f := by
    intro p q h
    exact Subtype.ext (congrArg (fun z => z.2.val.val) h)
  rw [←Fintype.card_subtype]
  calc Fintype.card T ≤ _ := Fintype.card_le_of_injective f hf
       _ = _ := Fintype.card_sigma
       _ ≤ ∑ _ : V, D^(k-1) := sum_le_sum fun x _ => point_extensions_le hD (Fin.last k) hk x x
       _ = _ := by simp

/-- Almost all fixed-length walks are injective in an almost-regular graph of large degree. -/
lemma noninj_card_le [Fintype V] [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (k : ℕ) :
    #{p : Trace G k | ¬ Function.Injective p.atPos} ≤ (k+1)^2 * Fintype.card V * D^(k-1) := by
  classical
  let S (i j : Fin (k+1)) := if i.val < j.val then univ.filter (fun p : Trace G k => p i=p j) else ∅
  have hcov : univ.filter (fun p : Trace G k => ¬ Function.Injective p.atPos) ⊆
      univ.biUnion (fun i => univ.biUnion (S i)) := by
    intro p hp
    have h := (mem_filter.mp hp).2; unfold Function.Injective at h; push Not at h
    obtain ⟨i,j,heq,hn⟩ := h
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hn (Fin.ext h)) with hlt|hgt
    · exact mem_biUnion.mpr ⟨i, mem_univ _, mem_biUnion.mpr ⟨j,mem_univ _,by simp [S,show i < j from hlt,heq]⟩⟩
    · exact mem_biUnion.mpr ⟨j, mem_univ _, mem_biUnion.mpr ⟨i,mem_univ _,by simp [S,show j < i from hgt,heq]⟩⟩
  have hS (i j : Fin (k+1)) : #(S i j) ≤ Fintype.card V * D^(k-1) := by
    by_cases hlt : i.val < j.val
    swap; · simp [S,show ¬i < j from hlt]
    have hlen : i.val+(j.val-i.val) ≤ k := by omega
    let B := univ.filter (fun p : Trace G (j.val-i.val) => first p = last p)
    have hS' : S i j ⊆ univ.filter (fun p : Trace G k => seg p i.val (j.val-i.val) hlen ∈ B) := by
      intro p hp
      have hp' : p i = p j := by simpa [S,show i < j from hlt] using hp
      simpa [B,first_seg,last_seg, Nat.add_sub_of_le hlt.le] using hp'
    calc _ ≤ _ := card_le_card hS'
         _ ≤ _ := subtrace_lift_le hD hlen B
         _ ≤ Fintype.card V * D^((j.val-i.val)-1) * D^(k-(j.val-i.val)) :=
           Nat.mul_le_mul_right _ (looptrace_card_le hD _ (by omega))
         _ = _ := by rw [mul_assoc, ←pow_add, show ((j.val-i.val)-1)+(k-(j.val-i.val))=k-1 by omega]
  calc _ ≤ _ := card_le_card hcov
       _ ≤ _ := card_biUnion_le
       _ ≤ ∑ _ : Fin (k+1), ((k+1) * (Fintype.card V * D^(k-1))) := by
         apply sum_le_sum; intro i _
         calc _ ≤ _ := card_biUnion_le
              _ ≤ ∑ _ : Fin (k+1), (Fintype.card V * D^(k-1)) := sum_le_sum fun j _ => hS i j
              _ = _ := by simp
       _ = _ := by simp; ring

lemma clean_count_upper [Fintype V] (k B : ℕ) :
    #{p : Trace G k | Clean B p} ≤ (Fintype.card V)^2 * pathCap B k := by
  classical
  let T := {p : Trace G k // Clean B p}
  let f : T → Σ s : V × V, CleanEnds G k B s.1 s.2 := fun p =>
    ⟨(first p.val,last p.val), p.val, rfl,rfl,p.prop⟩
  have hinj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun a => a.2.val) h)
  rw [← Fintype.card_subtype]
  calc Fintype.card T ≤ _ := Fintype.card_le_of_injective f hinj
       _ = _ := Fintype.card_sigma
       _ ≤ ∑ _ : V×V, pathCap B k := sum_le_sum fun i _ => clean_ends_card_le ..
       _ = _ := by simp [sq]

/-- Walk decomposition relative to a blocking threshold. -/
lemma unclean_card_le [Fintype V] [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    (k B : ℕ) (f : ℕ → ℕ) (hf : ∀ j, 2 ≤ j → j ≤ k → #{p : Trace G j | Rich G B j (first p) (last p)} ≤ f j) :
    #{p : Trace G k | ¬Clean B p} ≤ (k+1)^2 * Fintype.card V * D^(k-1) +
      (k+1) * ∑ j : Fin (k+1), f j * D^(k-j.val) := by
  classical
  let T (i j : Fin (k+1)) := if h : i.val+j.val ≤ k ∧ 2 ≤ j.val then
      univ.filter (fun p : Trace G k => let z:=seg p i.val j.val h.1; Rich G B j (first z) (last z)) else ∅
  have hcov : univ.filter (fun p : Trace G k => ¬Clean B p) ⊆
      (univ.filter fun p : Trace G k => ¬Function.Injective p.atPos) ∪ univ.biUnion (fun i => univ.biUnion (T i)) := by
    intro p hp
    by_cases h : Function.Injective p.atPos
    swap; · exact mem_union_left _ (by simpa using h)
    apply mem_union_right
    have hz := (mem_filter.mp hp).2
    simp only [Clean, h, true_and, not_forall, not_not] at hz
    obtain ⟨i,j,hij,hj,hR⟩ := hz
    apply mem_biUnion.mpr
    refine ⟨⟨i,by omega⟩, mem_univ _, mem_biUnion.mpr ⟨⟨j,by omega⟩,mem_univ _, ?_⟩⟩
    simpa [T,hij,hj,first_seg,last_seg] using hR
  have hT (i j : Fin (k+1)) : #(T i j) ≤ f j * D^(k-j.val) := by
    by_cases h : i.val+j.val ≤ k ∧ 2 ≤ j.val
    · let Z := univ.filter (fun z : Trace G j.val => Rich G B j (first z) (last z))
      calc _ = #{p : Trace G k | seg p i.val j.val h.1 ∈ Z} := by simp [T,Z,h]
           _ ≤ Z.card * D^(k-j.val) := subtrace_lift_le hD h.1 Z
           _ ≤ _ := Nat.mul_le_mul_right _ (hf _ h.2 (by omega))
    · simp [T,h]
  calc _ ≤ _ := card_le_card hcov
       _ ≤ _ := card_union_le ..
       _ ≤ _ := Nat.add_le_add (noninj_card_le hD k) card_biUnion_le
       _ ≤ _ := Nat.add_le_add_left (k := (k+1)^2 * Fintype.card V * D^(k-1)) <| calc
         _ ≤ ∑ _ : Fin (k+1), ∑ j : Fin (k+1), f j * D^(k-j.val) := by
           apply sum_le_sum; intro i _
           exact card_biUnion_le.trans (sum_le_sum fun j _ => hT i j)
         _ = _ := by simp

end Erdos571.PathCount
