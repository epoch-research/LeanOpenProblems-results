import Submission.Ostmann97.Grid97

/-! Blockwise subformula lemmas for the 97-threshold finite obstruction. -/
open Ostmann97 Sat
namespace Ostmann97Seg
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def initialBlock : List (List Literal) :=
  [[Literal.pos (idA 0)]] ++
  [(List.range 97).map (fun r => Literal.pos (idAH r))] ++
  (List.range 750).map (fun i => [Literal.neg (idAH ((2*i)%97)), Literal.neg (idA i)]) ++
  [(List.range 97).map (fun r => Literal.pos (idBH r))] ++
  candidatesB.map (fun b => [Literal.neg (idBH (b%97)), Literal.neg (idB b)])

def rowBlock (start len : ℕ) : List (List Literal) :=
  (List.range' start len).flatMap (fun i =>
    (candidatesB.filter (fun b => forbidden (2*i+b))).map
      (fun b => [Literal.neg (idA i), Literal.neg (idB b)]))

def targetBlock (start len : ℕ) : List (List Literal) :=
  ((targets.drop start).take len).flatMap selections

def select (mask : ℕ) (block : List (List Literal)) : List (List Literal) :=
  ((block.zipIdx 0).filter (fun c => mask.testBit c.2)).map Prod.fst

theorem select_sublist (mask : ℕ) (block : List (List Literal)) :
    (select mask block).Sublist block := by
  unfold select
  have h := (List.filter_sublist (p := fun c => mask.testBit c.2)
    (l := block.zipIdx 0)).map Prod.fst
  simpa only [List.zipIdx_map_fst] using h

theorem select_valid (mask : ℕ) (block : List (List Literal))
    (v : Valuation) (h : v.satisfies_fmla block) :
    v.satisfies_fmla (select mask block) :=
  ⟨fun c hc => h.1 c ((select_sublist mask block).subset hc)⟩

theorem initialBlock_valid (v : Valuation) (h : v.satisfies_fmla finiteCNF) :
    v.satisfies_fmla initialBlock := by
  refine ⟨fun c hc => h.1 c ?_⟩
  unfold finiteCNF
  exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hc)))

theorem rowBlock_valid (start len : ℕ) (hb : start+len ≤ 750)
    (v : Valuation) (h : v.satisfies_fmla finiteCNF) :
    v.satisfies_fmla (rowBlock start len) := by
  refine ⟨fun c hc => h.1 c ?_⟩
  obtain ⟨i, hi, hc⟩ := List.mem_flatMap.mp hc
  have hi' : i ∈ List.range 750 := by
    simp only [List.mem_range', List.mem_range] at *
    omega
  have hbad : c ∈ (List.range 750).flatMap (fun i =>
      (candidatesB.filter (fun b => forbidden (2*i+b))).map
        (fun b => [Literal.neg (idA i), Literal.neg (idB b)])) :=
    List.mem_flatMap.mpr ⟨i, hi', hc⟩
  unfold finiteCNF
  exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hbad)))

theorem targetBlock_valid (start len : ℕ) (v : Valuation)
    (h : v.satisfies_fmla finiteCNF) :
    v.satisfies_fmla (targetBlock start len) := by
  refine ⟨fun c hc => h.1 c ?_⟩
  obtain ⟨p, hp, hc⟩ := List.mem_flatMap.mp hc
  have hp' : p ∈ targets :=
    (List.drop_sublist _ _).subset ((List.take_sublist _ _).subset hp)
  have ht : c ∈ targets.flatMap selections := List.mem_flatMap.mpr ⟨p, hp', hc⟩
  unfold finiteCNF
  exact List.mem_append.mpr (Or.inr ht)

theorem append_valid (v : Valuation) (f g : List (List Literal))
    (hf : v.satisfies_fmla f) (hg : v.satisfies_fmla g) :
    v.satisfies_fmla (f ++ g) := by
  constructor
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hf.1 c hc
  · exact hg.1 c hc
end Ostmann97Seg
