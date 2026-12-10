import Submission.Erdos713.FineLocal
import Submission.Erdos713.PPath

/-! An individual incidence can be routed after the roles and all older ports have been fixed. -/
open scoped BigOperators Classical
set_option linter.unusedSectionVars false
namespace E713.Fine
open RunKernel PPath

variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
noncomputable section

abbrev wfun (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V)
    (k : ℕ) (a b : V) : Trace k V → ℝ := weight (fun _:Fin k=>P D K Δ pin near) (A D Δ) a b

def densityAt (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V)
    (k : ℕ) (a b : V) := event (wfun D K Δ pin near k a b) (Good pin near a b)

def contam (pin : V→V→Finset W) (near : W→Finset V) {k:ℕ} (r : Trace k V) (z : V) :=
  ∃ w∈markSet pin r, z∈near w

def spectator (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V)
    (k : ℕ) (a b z : V) := event (wfun D K Δ pin near k a b) (fun r => Good pin near a b r ∧ contam pin near r z)

lemma locals_hit {k:ℕ} {r : Trace k V} (i : Fin k) (d : Pattern.Cell) :
    coreHit (locals r (i,d)) (r i).1 (r i).2 := by
  cases d with
  | value => exact .inl rfl
  | center => exact .inr (.inr (.inr rfl))
  | wing s => cases s <;> first | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl))

lemma wfun_nonneg (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V)
    {k:ℕ} (a b:V) (hS : Bi (A D Δ)) : ∀r : Trace k V, 0 ≤ wfun D K Δ pin near k a b r :=
  weight_nonneg (fun _ => Wedge.strongRecord_nonneg D K Δ pin near) hS.nn a b

/-- One route avoiding every forbidden label, with light marks at all the other fixed roles. -/
theorem choose_trace (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V)
    {k:ℕ} (hk:5≤k) {σ ρ τ Ccap γ δ : ℝ} (hσ : 0≤σ) (hCcap : 0≤Ccap)
    (hS : Bi (A D Δ)) (hcap : ∀ L : ℕ, 4 ≤ L → ∀x y,(A D Δ^L) x y≤Ccap/(Fintype.card V:ℝ))
    (hp : ∀ L : ℕ, 1 ≤ L → ∀x y,(A D Δ^L) x y≤σ)
    (N : W→V→Prop) (hN : ∀ x u w,w∈pin x u→N w x ∨ N w u)
    (h2 : ∀w,∀ m : ℕ, 2 ≤ m → ∀z, push (A D Δ^m) (fun z => PortLight.mark (N w z)) z ≤ ρ)
    (near' : ∀w z,z ∉ near w→push (A D Δ) (fun z=>PortLight.mark (N w z)) z ≤τ)
    (a b : V) (spectators oldVertices : Finset V) (oldMarks : Finset W)
    (hd : γ ≤ Fintype.card V * densityAt D K Δ pin near k a b)
    (hs : ∀z∈spectators,(Fintype.card V:ℝ)*spectator D K Δ pin near k a b z ≤ δ)
    (hl : ∀w∈oldMarks,a∉near w ∧ b∉near w)
    (budget : spectators.card*δ + k*oldVertices.card*(Ccap*((1+3*(K:ℝ))*σ+σ)) +
      k*oldMarks.card*(Ccap*((2*(K:ℝ))*(max τ ρ+ρ))) < γ) :
    ∃r:Trace k V,0<wfun D K Δ pin near k a b r ∧ Good pin near a b r ∧
      Disjoint (coreSet r) oldVertices ∧ Disjoint (markSet pin r) oldMarks ∧
      ∀z∈spectators,¬contam pin near r z := by
  have npos : (0:ℝ)<Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨a⟩
  let w := wfun D K Δ pin near k a b
  have hn : ∀r,0≤w r := wfun_nonneg D K Δ pin near a b hS
  let Good' : Trace k V → Prop := Good pin near a b
  let Aux (r : Trace k V) := ∃z∈spectators,contam pin near r z
  let CoreHit' (j : Fin k) (z : V) (r : Trace k V) := coreHit z (r j).1 (r j).2
  let MarkHit' (j : Fin k) (z : W) (r : Trace k V) := z∈marked pin (r j).2
  let H := Ccap/(Fintype.card V:ℝ)
  have hH : 0≤H := div_nonneg hCcap npos.le
  have hc : ∀j,∀z∈oldVertices,event w (CoreHit' j z) ≤ H*((1+3*(K:ℝ))*σ+σ) := fun j z _ =>
    core_cost D K Δ pin near σ H hk hS hH hσ hcap hp z j a b
  have hm : ∀j,∀z∈oldMarks,event w (MarkHit' j z) ≤ H*((2*(K:ℝ))*(max τ ρ+ρ)) := fun j z hz =>
    mark_cost D K Δ pin near ρ H τ hk hS hH hcap z (N z) (fun x u=>hN x u z) (h2 z)
      j a b (near' z a (hl z hz).1) (near' z b (hl z hz).2)
  have ha := event_biUnion hn spectators (fun z r=>Good' r ∧ contam pin near r z)
  have hA : event w (fun r=>Good' r ∧ Aux r) ≤ spectators.card * (δ/Fintype.card V) := by
    refine (event_mono hn (fun r ⟨hg,z,hz,hj⟩ => ⟨z,hz,hg,hj⟩)).trans <| ha.trans ?_
    calc
      _ ≤ ∑ _z∈spectators,δ/Fintype.card V := Finset.sum_le_sum fun z hz => (le_div_iff₀ npos).mpr (by rw [mul_comm]; exact hs z hz)
      _ = _ := by simp
  have hd' : γ/Fintype.card V ≤ event w Good' := (div_le_iff₀ npos).mpr (by rw [mul_comm]; exact hd)
  have ht : event w (fun r=>Good' r ∧ Aux r) + k*oldVertices.card*(H*((1+3*(K:ℝ))*σ+σ)) +
      k*oldMarks.card*(H*((2*(K:ℝ))*(max τ ρ+ρ))) < event w Good' := by
    apply lt_of_lt_of_le _ hd'
    apply lt_of_le_of_lt (add_le_add (add_le_add hA le_rfl) le_rfl)
    dsimp [H]
    field_simp [npos.ne']; linarith only [budget]
  obtain ⟨r,hr,hg,haux,hu,hv⟩ := select_route w hn Good' Aux CoreHit' MarkHit' oldVertices oldMarks hc hm ht
  refine ⟨r,hr,hg,Finset.disjoint_left.mpr ?_,Finset.disjoint_left.mpr ?_,fun z hz hs => haux ⟨z,hz,hs⟩⟩
  · intro y hy hy'
    obtain ⟨⟨i,d⟩,_,rfl⟩ := Finset.mem_image.mp hy
    exact hu i _ hy' (locals_hit i d)
  · intro y hy hy'
    obtain ⟨j,_,hm⟩ := Finset.mem_biUnion.mp hy
    exact hv j y hy' hm

end
end E713.Fine
