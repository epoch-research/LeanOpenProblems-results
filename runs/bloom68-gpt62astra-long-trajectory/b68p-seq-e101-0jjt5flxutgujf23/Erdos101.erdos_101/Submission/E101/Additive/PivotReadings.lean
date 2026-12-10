import Submission.E101.Additive.PivotModel
import Mathlib.Algebra.MvPolynomial.Funext

/-! Client interface in the units of (1), with no matrix-column permutation
or denominator clearing at the call site. `H=(-u,-v,τ)`. -/
noncomputable section
namespace E101.Terminal.Pivot

@[ext] structure PacketData where
  W : Vec
  G : Factor → Vec
  H : Vec

def PacketData.encode (d : PacketData) (p : Point ℝ) : Raw := fun c =>
  if c.val<3 then d.W (Fin.ofNat 3 c.val) else if c.val<18 then d.G (Fin.ofNat 5 (c.val/3-1)) (Fin.ofNat 3 c.val)
  else ![d.H 2,-d.H 0,-d.H 1] (Fin.ofNat 3 c.val) / den p

def decode (p : Point ℝ) (Q : Raw) : PacketData :=
  ⟨block Q 0,fun f => block Q (f.val+1),![-den p*Q 19,-den p*Q 20,den p*Q 18]⟩

private theorem den_ne {p : Point ℝ} (h : Regular p) : den p ≠ 0 := mul_ne_zero h.z0 (sub_ne_zero.mpr h.z1)

private theorem blockW (d : PacketData) (p) : block (d.encode p) 0 = d.W := by funext k; fin_cases k <;> rfl
private theorem blockG (d : PacketData) (p) (f : Factor) : block (d.encode p) (f.val+1) = d.G f := by
  funext k; fin_cases f <;> fin_cases k <;> rfl

private theorem decode_encode {p : Point ℝ} (hn : den p ≠ 0) (d : PacketData) : decode p (d.encode p)=d := by
  apply PacketData.ext
  · exact blockW ..
  · funext f; exact blockG ..
  · funext k; fin_cases k <;> simp [decode,PacketData.encode,Fin.ofNat] <;> field_simp

private theorem encode_decode {p : Point ℝ} (h : Regular p) (Q : Raw) : (decode p Q).encode p=Q := by
  funext c; fin_cases c <;> first | rfl | simp [decode,PacketData.encode,Fin.ofNat,den_ne h]

/-- The physical scalar normal velocity, as a function on the whole wire. -/
def PacketData.value (d : PacketData) (p : Point ℝ) (r) (j : Slot r) (X Y : ℝ) :=
  nrm (d.W + ∑ f, p.eval (phi r j f) • d.G f) X Y + nrm d.H X Y * (p.eval (derivKey r j)-p.eval (dq r)*Y) +
  (p.z*d.H 0-d.H 1)/den p * (p.eval (pWire r)*X^2-p.eval (qWire r)*Y^2)

private theorem encode_read {p : Point ℝ} (h : Regular p) (r) (j : Slot r) (X Y : Expr) (d : PacketData) :
    read p r j X Y (d.encode p) = d.value p r j (p.eval X) (p.eval Y) := by
  rw [read_eq,blockW]
  simp only [blockG]
  simp [PacketData.value,nrm,sum5,Fin.sum_univ_succ,PacketData.encode,Fin.ofNat]
  field_simp [den_ne h]; ring

def PacketData.sample (d : PacketData) (p : Point ℝ) (r) (j : Slot r) (k : Fin 2) :=
  let v := chart r (level r j) (if k=0 then 0 else 1)
  d.value p r j (p.eval v.1) (p.eval v.2)

private theorem sample_eq {p : Point ℝ} (h : Regular p) (d : PacketData) (r) (j : Slot r) (k : Fin 2) :
    (matrix p (packet r)).mulVec (d.encode p) (endIdx j k) = d.sample p r j k := by
  rw [packet_end]; exact encode_read h r j _ _ d

/-- Any one physical packet, at its own start, recovers all of `(W,G,H)` in
the common gauge. The inputs of two different occurrences may have different
starts; only this packet's start and the steps must agree. -/
theorem packet_data_unique {p q : Point ℝ} (hp : Regular p) (hq : Regular q) {r} (hs : Shared p q r)
    {a b : PacketData} (g : a.G 3 2=b.G 3 2) (eqn : ∀ j k, a.sample p r j k=b.sample q r j k) : a=b := by
  have H : (matrix p (packet r)).mulVec (a.encode p) = (matrix q (packet r)).mulVec (b.encode q) := by
    funext i
    let j : Slot r := ⟨i.val/2,by omega⟩; let k : Fin 2 := ⟨i.val%2,by omega⟩
    rw [← show endIdx j k=i from Fin.ext (by dsimp [j,k,endIdx]; omega),sample_eq hp,sample_eq hq]; exact eqn j k
  rw [← hs.packet] at H
  have e := packet_unique hp r (U := a.encode p) (V := b.encode q) g H
  have de : decode p (b.encode q) = decode q (b.encode q) := by simp [decode,den,hs.1]
  exact (decode_encode (den_ne hp) a).symm.trans ((congrArg (decode p) e).trans (de.trans (decode_encode (den_ne hq) b)))

/-- Existence *and* uniqueness of the private readout, starting with an
actual vector in the kernel of the incidence derivative at the true point. -/
theorem motion_packet_data {p : Point ℝ} (h : Regular p) (r) {v : State}
    (hv : v ∈ (fderiv ℝ (incidences p) 0).ker) :
    ∃! d : PacketData, d.G 3 2=0 ∧ ∀ j k, d.sample p r j k = v r (endIdx j k) := by
  rw [physical_tangent_image h] at hv; obtain ⟨w,rfl⟩ := hv
  let Q := params p r w
  have eqn (j k) : (decode p Q).sample p r j k = profiles p w r (endIdx j k) := by
    rw [← sample_eq h,encode_decode h]; rfl
  exact ⟨decode p Q,⟨rfl,eqn⟩,fun d hd => packet_data_unique h h ⟨rfl,rfl,rfl⟩ hd.1
    (fun j k => (hd.2 j k).trans (eqn j k).symm)⟩

/-- Nonvacuity on any independently prescribed infinite sets, including
sets of permitted field scalars; neither of the starts has to be zero. -/
theorem regular_in_box {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) (T : Fin 7 → Set ℝ) (inf : ∀ i, (T i).Infinite) :
    ∃ v ∈ Set.pi Set.univ T, Regular (coords z v) := by
  classical
  by_contra! none
  exact goodPoly_ne hz h1 <| MvPolynomial.funext_set T inf fun v hv => by
    simp only [map_zero]; by_contra he; exact none v hv (regular_of_generic hz h1 he)

end E101.Terminal.Pivot
