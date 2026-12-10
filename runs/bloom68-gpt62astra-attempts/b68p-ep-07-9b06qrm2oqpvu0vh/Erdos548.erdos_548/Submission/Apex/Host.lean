import Submission.Apex.Mass
import Submission.Apex.Exchange
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# The single auxiliary vertex construction

Use stationary simple walk edge tables in the cone over the host, with `none`
as its cone vertex. Row `none` need not be diffuse: its label has already
witnessed failure. Only labellings entirely avoiding `none` must be injective.
Each of the `k + 1` tree vertices has probability `n / (2 * m + 2 * n)` of
mapping to the cone vertex, where `m` is the number of host edges. At strict
density the expected number mapped there is less than one. Hence some
positive-mass labelling omits the cone vertex and gives a copy in the host.
-/
namespace Erdos548.Diffuse.Apex
open Finset SimpleGraph
noncomputable section
variable {V W : Type*} [Fintype W]

/-- Unnormalized symmetric directed arc table of the cone graph. -/
def arc (G : SimpleGraph W) [DecidableRel G.Adj] : Option W → Option W → ℝ
  | none,none => 0
  | some _,none | none,some _ => 1
  | some x,some y => if G.Adj x y then 1 else 0

variable (G : SimpleGraph W) [DecidableRel G.Adj]
omit [Fintype W] in
private lemma arc_sym (x y : Option W) : arc G x y = arc G y x := by
  cases x <;> cases y <;> simp [arc,G.adj_comm]

omit [Fintype W] in
private lemma arc_range (x y : Option W) : 0 ≤ arc G x y ∧ arc G x y ≤ 1 := by
  cases x <;> cases y <;> simp [arc]; split_ifs <;> norm_num

private def size (x : Option W) := ∑ y, arc G x y
private def vol := ∑ x, size G x

private lemma apex_size : size G none = (Fintype.card W : ℝ) := by
  simp [size,Fintype.sum_option,arc]

private lemma real_size (x : W) : size G (some x) = 1 + (G.degree x : ℝ) := by
  simp only [size,Fintype.sum_option,arc,Finset.sum_boole,← G.neighborFinset_eq_filter,card_neighborFinset_eq_degree]

private lemma calc_vol : vol G = 2 * (G.edgeSet.ncard:ℝ) + 2 * Fintype.card W := by
  have hcount : ∑ a, G.degree a = 2 * G.edgeSet.ncard := by
    rw [G.sum_degrees_eq_twice_card_edges,G.edgeFinset_card,Set.fintypeCard_eq_ncard]
  have hreal : ∑ a, (G.degree a:ℝ) = 2 * (G.edgeSet.ncard:ℝ) := by exact_mod_cast hcount
  simp [vol,Fintype.sum_option,apex_size,real_size,sum_add_distrib,hreal]; ring

variable [Nonempty W]
private lemma pos_size (x : Option W) : 0 < size G x := by
  cases x with
  | none => rw [apex_size]; exact Nat.cast_pos.mpr Fintype.card_pos
  | some v => rw [real_size]; positivity

private lemma pos_vol : 0 < vol G := by
  rw [calc_vol]; have : 0 < (Fintype.card W:ℝ) := Nat.cast_pos.mpr Fintype.card_pos; positivity

/-- Balanced, marked-maximal transition data. -/
private def data (T : SimpleGraph V) (d : ℕ) : EdgeData T (MaxAt (none : Option W)) d where
  node _ x := size G x / vol G
  nonneg _ x := div_nonneg (pos_size G x).le (pos_vol G).le
  total _ := by rw [← sum_div,← vol,div_self (pos_vol G).ne']
  move _ _ x y := arc G x y / size G x
  step := by
    intro u v _ x _
    refine ⟨fun y => div_nonneg (arc_range G x y).1 (pos_size G x).le, ?_, ?_⟩
    · rw [← sum_div,← size,div_self (pos_size G x).ne']
    intro ho; cases x with
    | none => exact (ho (Set.mem_singleton _)).elim
    | some a =>
      refine ⟨?_,fun y => div_le_div_of_nonneg_right (arc_range G _ y).2 (pos_size G _).le⟩
      intro y hn hy; obtain rfl := Set.mem_singleton_iff.mp hy; exact hn (by simp [arc])
  balance := by
    intro u v _ x y
    rw [arc_sym G x y]; field_simp [(pos_vol G).ne',(pos_size G x).ne',(pos_size G y).ne']

/-- No positive degree gap or minimum degree is required. The hypothesis uses
order, so that the right coefficient is valid for a singleton tree as well. -/
theorem finite_density [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (h : (Fintype.card V : ℝ) * Fintype.card W < 2*(G.edgeSet.ncard:ℝ) + 2 * Fintype.card W) :
    T.IsContained G := by
  classical
  let D := data G T T.edgeSet.ncard
  obtain ⟨m,nn,tot,inj,node,edge⟩ := D.exists_law (none:Option W)
    (fun _ _ _ hp ho => (hp.member ho).1) (max_exchange none) hT le_rfl
  have ex : ∃ f, m f ≠ 0 ∧ ∀ u, f u ≠ none := by
    by_contra! hbad
    have bound (f : V → Option W) : m f ≤ ∑ u : V, if f u = none then m f else 0 := by
      by_cases hz : m f = 0
      · simp [hz]
      · obtain ⟨u,hu⟩ := hbad f hz
        simpa only [if_pos hu] using (single_le_sum (f := fun u => if f u = none then m f else 0)
          (fun u (_ : u ∈ (univ:Finset V)) => by split <;> simp [nn]) (mem_univ u))
    have hb : 1 ≤ (Fintype.card V:ℝ) * (Fintype.card W / vol G) := calc
      1 = ∑ f, m f := tot.symm
      _ ≤ ∑ f, ∑ u : V, if f u = none then m f else 0 := sum_le_sum fun f _ => bound f
      _ = ∑ u : V, mass m (fun f => f u = none)  := by
        rw [sum_comm]; apply sum_congr rfl; intro u _; unfold mass
        apply sum_congr rfl; intro f _; by_cases hc : f u = none <;> simp [hc]
      _ = _ := by simp only [node,D,data,apex_size,sum_const,card_univ,nsmul_eq_mul]
    rw [← mul_div_assoc,le_div_iff₀ (pos_vol G),one_mul,calc_vol] at hb
    exact (not_lt_of_ge hb) h
  obtain ⟨f,hf,clear⟩ := ex
  have lift (v : V) : ∃ x, f v = some x := by
    cases he : f v with
    | none => exact (clear v he).elim
    | some x => exact ⟨x,rfl⟩
  choose g hg using lift
  refine ⟨Hom.toCopy (A := T) (B := G) ⟨g,?_⟩ ?_⟩
  · intro u v huv; by_contra hno
    have hb := term_le_mass nn (event := fun z => z u = some (g u) ∧ z v = some (g v)) (a := f) ⟨hg u,hg v⟩
    rw [edge u v huv] at hb
    simp [D,data,arc,hno] at hb
    exact hf (hb.antisymm (nn f))
  · intro a b he; exact inj f hf clear ((hg a).trans ((congrArg some he).trans (hg b).symm))

end
end Erdos548.Diffuse.Apex

namespace Erdos548.ApexResult
open SimpleGraph
/-- Erdős–Sós at the strict average-degree threshold on a nonempty host. -/
theorem strict (n k : ℕ) (hn : 0 < n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) * n < 2 * (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) : T.IsContained G := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply Diffuse.Apex.finite_density G T hT
  have h := (Rat.cast_lt (K := ℝ)).mpr H
  push_cast at h
  simp only [Fintype.card_fin, Nat.cast_succ]
  linarith only [h]

end Erdos548.ApexResult
