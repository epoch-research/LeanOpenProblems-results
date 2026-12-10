import Submission.CKPath

/-! # Counting ordered path words and their extensions -/
namespace Erdos571.CK.PathCounting
open Finset Function SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private abbrev Chain {n : ℕ} (p : Fin (n+1) → V) : Prop :=
  ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)

private noncomputable abbrev paths (n : ℕ) : Finset (Fin (n+1) → V) :=
  univ.filter fun p => Injective p ∧ Chain G p

private theorem card_zero : (paths G 0).card = Fintype.card V := by
  have : paths G 0 = univ := by
    ext p
    simp [paths, Chain]; intro i j _; exact Subsingleton.elim i j
  rw [this]
  simp

private theorem grow (n d : ℕ) (hd : ∀ x, d ≤ G.degree x) :
    (paths G n).card * (d-(n+1)) ≤ (paths G (n+1)).card := by
  let options (p : Fin (n+1) → V) := G.neighborFinset (p 0) \ univ.image p
  have hopt (p : Fin (n+1) → V) : d-(n+1) ≤ (options p).card := by
    have hsize : (univ.image p).card ≤ n+1 := by simpa using (card_image_le (s:=univ) (f:=p))
    have hdegree : d ≤ (G.neighborFinset (p 0)).card := hd (p 0)
    have hdiff := le_card_sdiff (univ.image p) (G.neighborFinset (p 0))
    dsimp [options]
    omega
  let dom := (paths G n).sigma options
  let emit : (Σ _ : Fin (n+1) → V, V) → Fin (n+1+1) → V := fun ⟨p,v⟩ => Fin.cons v p
  have hdom : dom.image emit ⊆ paths G (n+1) := by
    rintro _ hp
    obtain ⟨⟨p,v⟩,h, rfl⟩ := mem_image.mp hp
    have := mem_sigma.mp h
    obtain ⟨hp,hv⟩ := this
    have ⟨hi,hc⟩ := (mem_filter.mp hp).2
    have ⟨ha,hv'⟩ := mem_sdiff.mp hv
    have hvr : v ∉ Set.range p := by simpa using hv'
    refine mem_filter.mpr ⟨mem_univ _, Fin.cons_injective_of_injective hvr hi, ?_⟩
    intro i
    induction i using Fin.cases with
    | zero => simpa [emit] using ((G.mem_neighborFinset _ _).mp ha).symm
    | succ j => simpa [emit,Fin.castSucc_succ] using hc j
  have hinj : Injective emit := by
    rintro ⟨f,v⟩ ⟨g,w⟩ he
    have hv := congrFun he 0
    have hfg := congrArg (fun t : Fin (n+1+1) → V => fun i : Fin (n+1) => t i.succ) he
    simp [emit] at hv hfg
    congr
  calc
    _ = ∑ _p ∈ paths G n, (d - (n+1)) := by simp
    _ ≤ ∑ p ∈ paths G n, (options p).card := sum_le_sum (fun p _ => hopt p)
    _ = dom.card := (card_sigma _ _).symm
    _ = (dom.image emit).card := (card_image_of_injective _ hinj).symm
    _ ≤ _ := card_le_card hdom

/-- Lower bound on the number of ordered simple `l`-edge paths in a host of
minimum degree at least `d`. -/
theorem card_seq_lower_raw (l d : ℕ) (hd : ∀ x, d ≤ G.degree x) :
    Fintype.card V * (d - l)^l ≤
    (univ.filter fun p : Fin (l+1) → V => Injective p ∧
      ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)).card := by
  change _ ≤ (paths G l).card
  induction l with
  | zero => simpa using (card_zero G).ge
  | succ l ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    refine le_trans ?_ (grow G l d hd)
    apply Nat.mul_le_mul_right
    refine le_trans ?_ ih
    gcongr
    omega

omit [Fintype V] [DecidableRel G.Adj] in
private theorem chain_maps {l : ℕ} {p : Fin (l+1) → V} (hp : Chain G p)
    {i j : Fin (l+1)} (hij : (pathGraph (l+1)).Adj i j) : G.Adj (p i) (p j) := by
  rcases pathGraph_adj.mp hij with hij | hji
  · let i' : Fin l := ⟨i.val, by omega⟩
    have e : i'.succ = j := Fin.ext hij
    simpa [i', ← e] using hp i'
  · let j' : Fin l := ⟨j.val, by omega⟩
    have e : j'.succ = i := Fin.ext hji
    simpa [j', ← e] using (hp j').symm

/-- A family of paths agreeing at every index in a fixed nonempty set `S`
has at most one factor of `D` per unfixed vertex. No injectivity needed. -/
theorem card_paths_fixed_le {l D : ℕ} (hD : ∀ x, G.degree x ≤ D)
    (S : Finset (Fin (l+1))) (hS : S.Nonempty) (P : Finset (Fin (l+1) → V))
    (hP : ∀ p ∈ P, ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ))
    (hAgree : ∀ p ∈ P, ∀ q ∈ P, ∀ i ∈ S, p i = q i) :
    P.card ≤ D ^ (l+1-S.card) := by
  by_cases hall : S = univ
  · subst S
    simp only [card_univ, Fintype.card_fin, Nat.sub_self, pow_zero]
    exact card_le_one.mpr (fun p hp q hq => funext fun i => hAgree p hp q hq i (mem_univ _))
  obtain hP0|⟨p0,hp0⟩ := P.eq_empty_or_nonempty
  · simp [hP0]
  have hcross : ∃ a ∈ S, ∃ b ∉ S, (pathGraph (l+1)).Adj a b := by
    by_contra! h
    have step {a b} (hab : (pathGraph (l+1)).Walk a b) (ha : a ∈ S) : b ∈ S := by
      induction hab with
      | nil => exact ha
      | cons hxy rest ih => apply ih; by_contra hn; exact h _ ha _ hn hxy
    apply hall
    obtain ⟨a,ha⟩ := hS
    exact eq_univ_of_forall (fun b => step ((pathGraph_preconnected _ a b).some) ha)
  obtain ⟨a,ha,b,hb,hab⟩ := hcross
  let f (p : Fin (l+1) → V) := p b
  have hsub : P.image f ⊆ G.neighborFinset (p0 a) := by
    rintro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (G.mem_neighborFinset _ _).mpr ((hAgree p hp p0 hp0 a ha) ▸ chain_maps G (hP p hp) hab)
  have hcard : S.card < l+1 := by
    have := (card_lt_card (ssubset_univ_iff.mpr hall))
    simpa using this
  have hfiber (v) (hv : v ∈ P.image f) : (P.filter (fun p => f p = v)).card ≤ D^(l+1-(S.card+1)) := by
    have ih := card_paths_fixed_le hD (insert b S) (insert_nonempty _ _) (P.filter (fun p => f p=v))
      (fun p hp => hP _ (mem_filter.mp hp).1) (by
        intro p hp q hq i hi
        obtain rfl|hi := mem_insert.mp hi
        · exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
        · exact hAgree p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 i hi)
    simpa [card_insert_of_notMem hb] using ih
  calc
    _ ≤ D^(l+1-(S.card+1)) * (P.image f).card := card_le_mul_card_image P _ hfiber
    _ ≤ D^(l+1-(S.card+1)) * D := Nat.mul_le_mul_left _ ((card_le_card hsub).trans (hD _))
    _ = D^(l+1-S.card) := by rw [← pow_succ]; congr 1; omega
termination_by l+1-S.card
decreasing_by simp [Finset.card_insert_of_notMem hb]; omega

/-- Specialized to the indices of a fixed contiguous segment. -/
theorem card_paths_extend_segment_le_raw {l j i D : ℕ} (hD : ∀ x, G.degree x ≤ D)
    (hi : i+j≤l) (P : Finset (Fin (l+1) → V))
    (hP : ∀ p ∈ P, ∀ a : Fin l, G.Adj (p a.castSucc) (p a.succ))
    (hAgree : ∀ p ∈ P, ∀ q ∈ P, ∀ a : Fin (j+1),
      p ⟨i+a.val,by omega⟩ = q ⟨i+a.val,by omega⟩) :
    P.card ≤ D^(l-j) := by
  let inj : Fin (j+1) ↪ Fin (l+1) := ⟨fun a => ⟨i+a.val,by omega⟩, by
    intro a b hab
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hab))⟩
  let S := univ.map inj
  have hS : S.Nonempty := univ_nonempty.map
  have := card_paths_fixed_le G hD S hS P hP (by
    intro p hp q hq u hu
    obtain ⟨a,_,rfl⟩ := mem_map.mp hu
    exact hAgree p hp q hq a)
  simpa [S] using this

end Erdos571.CK.PathCounting

namespace Erdos571.CK
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Lower bound for all labelled simple path words. -/
theorem card_seqPaths_lower (l d : ℕ) (hd : ∀ v, d ≤ G.degree v) :
    Fintype.card V * (d - l)^l ≤ (seqPaths G l).card := by
  have hl := PathCounting.card_seq_lower_raw G l d hd
  convert! hl using 2
  ext p
  simp only [mem_seqPaths, IsSeqPath, mem_filter, mem_univ, true_and]

/-- Upper bound on words in any path family inducing a specified window at a
fixed offset. -/
theorem card_extend_cut_le {l j i D : ℕ} (hD : ∀v, G.degree v ≤ D) (hi : i+j≤l)
    (P : Finset (Word V l)) (hP : P ⊆ seqPaths G l) (q : Word V j) :
    (P.filter (fun p => cut p i j hi = q)).card ≤ D^(l-j) := by
  apply PathCounting.card_paths_extend_segment_le_raw G hD hi
  · intro p hp
    have hp' : p ∈ seqPaths G l := hP (mem_filter.mp hp).1
    exact (mem_seqPaths.mp hp').2
  · intro p hp t ht a
    exact congrFun ((mem_filter.mp hp).2.trans (mem_filter.mp ht).2.symm) a

/-- Union bound on path extensions of any bad `j`-windows, anywhere along
an `l`-path.  This is useful even for `j=0` (a bad single vertex). -/
theorem card_meets_bad_window_le {l j D : ℕ} (hD : ∀v, G.degree v ≤ D)
    (P : Finset (Word V l)) (hP : P ⊆ seqPaths G l) (B : Finset (Word V j)) :
    (P.filter (fun p => ∃ i : ℕ, ∃ h : i+j≤l, cut p i j h ∈ B)).card ≤
      (l+1)*D^(l-j)*B.card := by
  let W (i : Fin (l+1)) := if hi : i.val+j≤l then
    B.biUnion (fun q => P.filter (fun p => cut p i.val j hi = q)) else ∅
  have hsub : P.filter (fun p => ∃ i : ℕ, ∃ h : i+j≤l, cut p i j h ∈ B) ⊆ univ.biUnion W := by
    intro p hp
    obtain ⟨hp,i,hi,hB⟩ := mem_filter.mp hp
    refine mem_biUnion.mpr ⟨⟨i,by omega⟩,mem_univ _,?_⟩
    dsimp only [W]
    rw [dif_pos hi]
    exact mem_biUnion.mpr ⟨_,hB,mem_filter.mpr ⟨hp,rfl⟩⟩
  have hW (i : Fin (l+1)) : (W i).card ≤ B.card * D^(l-j) := by
    dsimp only [W]
    split
    next h =>
      refine (card_biUnion_le).trans ?_
      simpa using sum_le_sum (s:=B) (fun q _ => card_extend_cut_le G hD h P hP q)
    next => simp
  calc
    _ ≤ (univ.biUnion W).card := card_le_card hsub
    _ ≤ ∑ i, (W i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin (l+1), B.card*D^(l-j) := sum_le_sum (fun i _ => hW i)
    _ = _ := by simp; ring

end Erdos571.CK
