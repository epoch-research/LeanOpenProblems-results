import Submission.EG184.Targets184
import Submission.EG184.LinkSupply184

/-! Private routing cells for the compressor.  The unit `u = ⌊s/X⁸⌋`
satisfies `u X⁸ ≤ s ≤ 2u X⁸`, giving simultaneous floor-safe estimates
for the threshold, saturation, and the chunk size `B = u X³`. -/
open SimpleGraph
open scoped Classical
namespace EG184Work.Compress184
open Tolerant184
variable {V : Type*} [Fintype V]

structure Scale (s h m X : ℕ) where
  (b r σ ℓ B : ℕ)
  budget_eq : b = s/X^3
  rate_eq : r = b/10
  sat_eq : σ = b/4
  length_eq : ℓ = 18*X
  r_pos : 0 < r
  σ_pos : 0 < σ
  B_pos : 0 < B
  degree : σ+2+r ≤ b
  budget : 2*m*ℓ/σ + (2*m/r + 10*B + 16*X) + (6*B+8*X)*(ℓ+1) ≤ b
  residue : 4*X*b ≤ s
  iface : (2*m/r + 4*X)*X^2 ≤ 16*s
  charge : m/B + (4*X)*(2*r+1) ≤ 8*h

set_option exponentiation.threshold 1024 in
set_option maxHeartbeats 800000 in
theorem scale_exists {s h m X : ℕ} (hX : 100000 ≤ X) (hs : X^1000 ≤ s)
    (hsize : s ≤ X*h) (hm : X^8*m ≤ s^2) : Nonempty (Scale s h m X) := by
  let u := s / X^8
  have hx : 1 ≤ X := by omega
  have hp (k : ℕ) : 0 < X^k := pow_pos (by omega) _
  have mono {i j : ℕ} (e : i ≤ j) := Nat.pow_le_pow_right hx e
  have up : 0 < u := (Nat.div_pos ((mono (by decide : 8 ≤ 1000)).trans hs) (hp _))
  have lo : u*X^8 ≤ s := Nat.div_mul_le_self ..
  have hi : s ≤ 2*(u*X^8) := by
    have lt : s < (u+1)*X^8 := (Nat.div_lt_iff_lt_mul (hp _)).mp (Nat.lt_succ_self u)
    have := Nat.mul_le_mul_right (X^8) (show u+1 ≤ 2*u by omega)
    nlinarith only [lt, this]
  have mass : m ≤ 4*u^2*X^8 := by
    apply Nat.le_of_mul_le_mul_left _ (hp 8)
    exact hm.trans ((Nat.pow_le_pow_left hi 2).trans_eq (by ring))
  have core : u*X^7 ≤ h := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < X by omega)
    calc X*(u*X^7) = u*X^8 := by ring
         _ ≤ X*h := lo.trans hsize
  let b := s/X^3
  let r := b/10
  let σ := b/4
  let ℓ := 18*X
  let B := u*X^3
  have lower : u*X^5 ≤ b := (Nat.le_div_iff_mul_le (hp 3)).mpr ((by ring : u*X^5*X^3 = u*X^8) ▸ lo)
  have upper : b ≤ 2*(u*X^5) := Nat.div_le_of_le_mul (hi.trans_eq (by ring))
  have hB : 0 < B := Nat.mul_pos up (hp _)
  have um {i j : ℕ} (e : i ≤ j) : u*X^i ≤ u*X^j := Nat.mul_le_mul_left _ (mono e)
  have const {k : ℕ} (e : k ≤ X) (i : ℕ) : k*(u*X^i) ≤ u*X^(i+1) := by
    convert Nat.mul_le_mul_right (u*X^i) e using 1; ring
  have ux (i : ℕ) : X^i ≤ u*X^i := Nat.le_mul_of_pos_left _ up
  have big : 10000*(u*X^4) ≤ b := (const (show 10000 ≤ X by omega) 4).trans lower
  have ubpos : 0 < u*X^4 := Nat.mul_pos up (hp _)
  have hr : 0 < r := by dsimp [r]; omega
  have hσ : 0 < σ := by dsimp [σ];omega
  have hhot : 2*m/r ≤ 8*(u*X^4) := by
    apply Nat.div_le_of_le_mul
    calc 2*m ≤ 2*(4*u^2*X^8) := Nat.mul_le_mul_left _ mass
         _ = (u*X^4)*(8*(u*X^4)) := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [r];omega)
  have sat : 2*m*ℓ/σ ≤ 1152*(u*X^4) := by
    apply Nat.div_le_of_le_mul
    have h8 : u*X^5 ≤ 8*σ := by dsimp [σ];omega
    calc 2*m*ℓ ≤ 2*(4*u^2*X^8)*ℓ := by gcongr
         _ = (u*X^5)*(144*(u*X^4)) := by dsimp [ℓ];ring
         _ ≤ (8*σ)*(144*(u*X^4)) := Nat.mul_le_mul_right _ h8
         _ = _ := by ring
  have hX3 : X ≤ u*X^3 := by simpa using ((ux 1).trans (um (by decide : 1 ≤ 3)))
  have hBpos : 1 ≤ u*X^3 := hB
  have h3 := um (by decide : 3 ≤ 4)
  refine ⟨⟨b,r,σ,ℓ,B,rfl,rfl,rfl,rfl,hr,hσ,hB,?_,?_,?_,?_,?_⟩⟩
  · dsimp [r,σ];omega
  · have q : (6*B+8*X)*(ℓ+1) ≤ 294*(u*X^4) := calc
      _ ≤ (14*(u*X^3))*(21*X) := Nat.mul_le_mul (by dsimp [B];omega) (by dsimp [ℓ];omega)
      _ = _ := by ring
    dsimp only [B] at *; omega
  · calc 4*X*b ≤ 4*X*(2*(u*X^5)) := Nat.mul_le_mul_left _ upper
         _ = 8*(u*X^6) := by ring
         _ ≤ u*X^7 := const (by omega) 6
         _ ≤ s := (um (by decide : 7 ≤ 8)).trans lo
  · have e : 2*m/r + 4*X ≤ 12*(u*X^4) := by omega
    calc _ ≤ (12*(u*X^4))*X^2 := Nat.mul_le_mul_right _ e
         _ = 12*(u*X^6) := by ring
         _ ≤ 16*s := by have := (um (by decide : 6 ≤ 8)).trans lo; omega
  · have q : m/B ≤ 4*(u*X^5) := by
      apply Nat.div_le_of_le_mul; exact mass.trans_eq (by dsimp [B];ring)
    have e : 4*X*(2*r+1) ≤ 12*(u*X^6) := calc
      _ ≤ 4*X*(3*r) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 4*X*(3*(u*X^5)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 (by dsimp [r];omega))
      _ = _ := by ring
    have H := (const (show 20 ≤ X by omega) 6).trans core
    have := um (by decide : 5 ≤ 6);omega

set_option maxHeartbeats 1200000 in
/-- Label the private parts from the audit. The separator is given arbitrary
labels, which are ignored: the actual private router deletes `S` from its fiber. -/
theorem core_parts (G : SimpleGraph V) (H : Finset V) {X m : ℕ} (hH : H.Nonempty)
    (hX : 100000 ≤ X) (n : Scale (Fintype.card V) H.card m X)
    (deg : ∀ v ∈ H, Fintype.card V ≤ X*(G.neighborFinset v ∩ H).card) :
    ∃ (S : Finset H) (g : ℕ) (f : H → Fin g), S.card*X^2 ≤ 4*Fintype.card V ∧ g ≤ 4*X ∧ ∀ c,
      Router (G.induce (H : Set V)) ((Finset.univ.filter (f · = c)) \ S) n.b n.ℓ := by
  classical
  let K := G.induce (H : Set V)
  let s := Fintype.card V
  let : Nonempty H := hH.to_subtype
  have hs : 0 < s := hH.card_pos.trans_le H.card_le_univ
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hd : (s:ℝ)/(2*X) ≤ K.minDegree := by
    obtain ⟨v,hv⟩ := K.exists_minimal_degree_vertex
    have h : s ≤ X*coreDegreeInto G H v := deg v v.prop
    rw [coreDegreeInto_eq_induce_degree] at h
    have hh : (s:ℝ) ≤ X*(K.degree v:ℝ) := by exact_mod_cast h
    rw [hv]; apply (div_le_iff₀ (by positivity)).mpr; nlinarith only [hh,mul_nonneg hx.le (Nat.cast_nonneg (K.degree v) : 0 ≤ (K.degree v : ℝ))]
  obtain ⟨S,parts,t,count,small,rt⟩ := audit_private_parts (s:=s) (X:=(X:ℝ)) K hs
    (by simpa [s] using H.card_le_univ) (by exact_mod_cast (show 400 ≤ X by omega)) hd
  have small' : S.card*X^2 ≤ 4*s := by exact_mod_cast ((le_div_iff₀ (pow_pos hx 2)).mp small)
  have hn : parts.Nonempty := by
    by_contra! he; have sm := t.omitted_per_split; rw [he] at sm
    have zs : S=∅ := Finset.card_eq_zero.mp (by simpa using sm)
    have cov := t.cover; rw [he,zs] at cov;simp at cov
    have hz := H.mem_attach (Classical.choice hH.to_subtype);rw [←cov] at hz;exact Finset.notMem_empty _ hz
  obtain ⟨P,hP⟩ := hn
  have part_iff (z : H) : (∃ Z ∈ parts, z ∈ Z) ↔ z ∉ S := by
    have he := congrArg (fun P : Finset H ↦ z ∈ P) t.cover
    simpa only [Finset.mem_biUnion,id_eq,Finset.mem_compl] using iff_of_eq he
  have find {z : H} (hz : z ∉ S) : ∃ Z ∈ parts, z ∈ Z := (part_iff z).mpr hz
  let owner (z : H) : parts := if h : z ∈ S then ⟨P,hP⟩ else ⟨(find h).choose,(find h).choose_spec.1⟩
  have own {z : H} (hz : z ∉ S) : z ∈ (owner z).val := by simpa [owner,hz] using (find hz).choose_spec.2
  let f (z : H) := parts.equivFin (owner z)
  refine ⟨S,parts.card,f,small',by exact_mod_cast count,fun c ↦ ?_⟩
  let C := parts.equivFin.symm c
  have eq : (Finset.univ.filter (f · = c)) \ S = C.val := by
    ext z; constructor
    · intro hz; obtain ⟨ha,ns⟩ := Finset.mem_sdiff.mp hz
      have e : owner z = C := parts.equivFin.injective (by simpa [C] using (Finset.mem_filter.mp ha).2)
      exact e ▸ own ns
    · intro hz
      have ns : z ∉ S := (part_iff z).mp ⟨C.val,C.prop,hz⟩
      have e : owner z = C := by
        by_contra ne;exact Finset.disjoint_left.mp (t.pairwise_disjoint (owner z).prop C.prop (fun eq ↦ ne (Subtype.ext eq))) (own ns) hz
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [f,e,C]⟩,ns⟩
  rw [n.budget_eq,n.length_eq]
  have hb : ⌊(s:ℝ)/(X:ℝ)^3⌋₊ = s/X^3 := by rw [←Nat.cast_pow,Nat.floor_div_eq_div]
  have hl : ⌊18*(X:ℝ)⌋₊ = 18*X := by exact_mod_cast (Nat.floor_natCast (R:=ℝ) (18*X))
  have hr : Router K C.val (s/X^3) (18*X) := by simpa only [hb,hl] using rt C C.prop
  convert hr using 1
  ext z; simpa only [Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and] using Finset.ext_iff.mp eq z

set_option maxHeartbeats 1600000 in
/-- The residual is finished on the order of the core, not of the ambient graph. -/
theorem finish_core {A : ℕ}
    (finish : ∀ {W : Type} [Fintype W] (R : SimpleGraph W),
      (Fintype.card W : ℝ)^(999/1000 : ℝ)/4 ≤ R.minDegree → cost R ≤ A*Fintype.card W)
    {V : Type} [Fintype V] (G : SimpleGraph V) (H : Finset V) (hH : H.Nonempty) {X b : ℕ}
    (hx : 0 < X) (hs : X^1000 ≤ Fintype.card V) (hb : 4*X*b ≤ Fintype.card V)
    (deg : ∀ v ∈ H, Fintype.card V ≤ X*(G.neighborFinset v ∩ H).card)
    (D : SimpleGraph H) (hD : D.maxDegree ≤ b) : cost (G.induce (H : Set V) \ D) ≤ A*H.card := by
  classical
  let K := G.induce (H : Set V)
  let : Nonempty H := hH.to_subtype
  let R := K \ D
  let s := Fintype.card V
  obtain ⟨v,hv⟩ := R.exists_minimal_degree_vertex
  have old : s ≤ X*K.degree v := by
    change _ ≤ X*(G.induce _).degree _
    rw [←coreDegreeInto_eq_induce_degree]; exact deg v v.prop
  have loss : K.degree v ≤ R.degree v + D.degree v := by
    have sub : K.neighborFinset v ⊆ R.neighborFinset v ∪ D.neighborFinset v := by
      intro w hw; have h := (K.mem_neighborFinset ..).mp hw
      by_cases hd : D.Adj v w
      · exact Finset.mem_union_right _ ((D.mem_neighborFinset ..).mpr hd)
      · exact Finset.mem_union_left _ ((R.mem_neighborFinset ..).mpr ⟨h,hd⟩)
    simpa only [card_neighborFinset_eq_degree] using (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  have e := (D.degree_le_maxDegree v).trans hD
  have res := old.trans (Nat.mul_le_mul_left X (loss.trans (Nat.add_le_add_left e _)))
  change 4*X*b ≤ s at hb
  have E : s ≤ 4*X*R.minDegree := by rw [hv]; nlinarith only [res,hb]
  have hsr : (0:ℝ) < s := by exact_mod_cast ((pow_pos hx 1000).trans_le hs)
  have hxr : (0:ℝ) < X := by exact_mod_cast hx
  have root : (X:ℝ) ≤ (s:ℝ)^(1/1000:ℝ) := calc
    _ = ((X:ℝ)^1000)^(1/1000:ℝ) := by rw [←Real.rpow_natCast,←Real.rpow_mul hxr.le];norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hs) (by norm_num)
  have key : X*(s:ℝ)^(999/1000:ℝ) ≤ s := calc
    _ ≤ (s:ℝ)^(1/1000:ℝ)*(s:ℝ)^(999/1000:ℝ) := by gcongr
    _ = _ := by rw [←Real.rpow_add hsr];norm_num
  apply (finish R ?_).trans_eq (by simp)
  have M : (Fintype.card H : ℝ)^(999/1000:ℝ) ≤ (s:ℝ)^(999/1000:ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show Fintype.card H ≤ s by simpa using H.card_le_univ)) (by norm_num)
  have scaled : (X:ℝ)*(s:ℝ)^(999/1000:ℝ) ≤ (X:ℝ)*(4*R.minDegree) :=
    key.trans (by exact_mod_cast (show s ≤ X*(4*R.minDegree) by simpa [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using E))
  have z : (Fintype.card H : ℝ)^(999/1000:ℝ)/4 ≤ (R.minDegree:ℝ) := by linarith only [M,le_of_mul_le_mul_left scaled hxr]
  convert z using 1 <;> congr! 2

end EG184Work.Compress184
