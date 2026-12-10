import Submission.Proof.ThreeCarriersFields

/-! # The fourth real reading
Specialize the abstract two-flip calculation to the relative closures in ℂ.
Conjugation is used on the numerical data and the constants, **not** assumed
to commute with the two field automorphisms. -/
namespace Audit104.ThreeCarriers
noncomputable section
open IntermediateField RectangleIncidence CarrierLift ChordDivisor MesoPack Set
open scoped ComplexConjugate
variable {k : Type} [Field k] [Algebra k ℝ] [Algebra k ℂ] [IsScalarTower k ℝ ℂ]

theorem unit_iff (p h : ℂ) : dist p h=1 ↔ (p-h)*(conj p-conj h)=1 := by
  rw [dist_eq_norm,← map_sub,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    show (1:ℂ) = ((1:ℝ):ℂ) from rfl,Complex.ofReal_inj]
  constructor
  · intro e; simp [e]
  · intro e; nlinarith [norm_nonneg (p-h)]

/-- Compare a constant graph with its conjugate-dual graph at a nonconstant
actual point. The ordered pair of constants is necessarily a real plane point. -/
theorem real_graph_center {x : ℂ} (a b : Const k) (hx : x ∉ Const k) (eq : OnUnit x (conj x) a b) :
    (b:ℂ)=conj (a:ℂ) := by
  let a' : Const k := ⟨conj (b:ℂ),const_conj b.2⟩
  let b' : Const k := ⟨conj (a:ℂ),const_conj a.2⟩
  have : IsAlgClosed (Const k) := (algebraicClosure.isAlgClosure k ℂ).isAlgClosed
  have tr := trans_of_nonconstant (k := Const k) (z := x) (fun c e ↦ hx (e ▸ c.2))
  have eq' : OnUnit x (conj x) a' b' := by
    change (x-conj (b:ℂ))*(conj x-conj (a:ℂ))=1
    change (x-(a:ℂ))*(conj x-(b:ℂ))=1 at eq
    simpa only [map_mul,map_sub,map_one,RCLike.conj_conj,mul_comm] using congrArg (starRingEnd ℂ) eq
  exact congrArg Subtype.val (center_unique tr eq eq').2

set_option maxHeartbeats 750000 in
theorem Readings.fourth_real {u : Fin 3 → ℝ} {p : Fin 3 → ℂ} {h : ℂ} (R : Readings k u p h)
    (hi : AlgebraicIndependent k ![u 0,u 1]) (inj : Function.Injective p) (unit : ∀ i, dist (p i) h=1)
    (localForm : LocalSeparated (Const k) (u 0:ℂ) (u 1:ℂ) (u 2:ℂ)) :
    ∃ M ∈ Const k, dist (p 0+p 1+p 2-h) M=1 := by
  let K := Const k; let Ω := PairC k u
  have : IsAlgClosed K := (algebraicClosure.isAlgClosure k ℂ).isAlgClosed
  have : IsAlgClosed Ω := (algebraicClosure.isAlgClosure (adjoin K {(u 0:ℂ),(u 1:ℂ)}) ℂ).isAlgClosed
  let v (i : Fin 3) : Ω := ⟨(u i:ℂ),complex_pair (clock_mem R.corner i)⟩
  obtain ⟨_,sep⟩ := localForm
  change Separated K (v 0) (v 1) (v 2) at sep
  have T : Trio K v := pair_trio hi R.corner (fun _ ↦ rfl)
  have ind (i j : Fin 3) (ne : i ≠ j) : (u i:ℂ) ∉ Pure K (u j:ℂ) := fun hv ↦
    T.independent j i ne.symm (mem_acl.mp (reflect_one Ω (a := v j) (v := v i) hv))
  let D (i : Fin 3) := Pure K (u i:ℂ)
  have iso (i) := iso_of_cart (z := p i) (D i) (complex_one ((R.pins i).unary 0)) (complex_one ((R.pins i).unary 1))
  have le (i) : D i ≤ Ω := acl_le (singleton_subset_iff.mpr (v i).2)
  let s (i) : Ω := ⟨p i,le i (iso i).1⟩; let r (i) : Ω := ⟨conj (p i),le i (iso i).2⟩
  have cen := iso_of_cart (z := h) Ω (complex_pair (R.center 0)) (complex_pair (R.center 1))
  let H : Ω := ⟨h,cen.1⟩; let J : Ω := ⟨conj h,cen.2⟩
  have recovers (i) : (u i:ℂ) ∈ acl K {((p i).re:ℂ),((p i).im:ℂ)} := by
    apply complex_pair; have hr := (R.pins i).recover; rwa [MesoPack.coord,Matrix.range_cons_cons_empty] at hr
  have nonconst (i) : p i ∉ K := by
    intro hp; obtain ⟨j,ne⟩ := exists_ne i
    obtain ⟨a,b⟩ := cart_of_iso (D j) ((D j).algebraMap_mem (⟨p i,hp⟩ : K)) ((D j).algebraMap_mem (⟨conj (p i),const_conj hp⟩ : K))
    exact ind i j ne.symm (acl_le (insert_subset a (singleton_subset_iff.mpr b)) (recovers i))
  have pureS (i) : s i ∈ Pure K (v i) := reflect_one Ω (v := s i) (a := v i) (iso i).1
  have pureR (i) : r i ∈ Pure K (v i) := reflect_one Ω (v := r i) (a := v i) (iso i).2
  have trS (i) : Transcendental K (s i) := trans_of_nonconstant (k := K) (z := s i) fun c e ↦ by
    have ee : p i=(c:ℂ) := congrArg Subtype.val e
    exact nonconst i (ee ▸ c.2)
  have trR (i) : Transcendental K (r i) := trans_of_nonconstant (k := K) (z := r i) fun c e ↦ by
    have ee : conj (p i)=(c:ℂ) := congrArg Subtype.val e
    have hK := const_conj (k := k) (ee ▸ c.2 : conj (p i)∈K)
    exact nonconst i (by simpa only [RCLike.conj_conj] using hK)
  have injS : Function.Injective s := fun _ _ e ↦ inj (congrArg Subtype.val e)
  have injR : Function.Injective r := fun _ _ e ↦ inj ((starRingEnd ℂ).injective (congrArg Subtype.val e))
  have units (i) : (s i-H)*(r i-J)=1 := Subtype.ext ((unit_iff ..).mp (unit i))
  have rank (i) : ¬ (H ∈ Pure K (v i) ∧ J ∈ Pure K (v i)) := by
    rintro ⟨a,b⟩; obtain ⟨j,ne⟩ := exists_ne i
    have a' : h∈D i := map_unary Ω.val (x := v i) (a := H) a
    have b' : conj h∈D i := map_unary Ω.val (x := v i) (a := J) b
    obtain ⟨a'',b''⟩ := cart_of_iso (k := k) (z := h) (D i) a' b'
    exact ind j i ne (acl_le (insert_subset a'' (singleton_subset_iff.mpr b'')) (complex_pair (R.back j)))
  have F : Frame K v s r H J := ⟨T,pureS,pureR,trS,trR,injS,injR,units,rank⟩
  obtain ⟨A,B,eq,nc⟩ := F.fourth (separated_all sep)
  let x := p 0+p 1+p 2-h
  let X := s 0+s 1+s 2-H; let Y := r 0+r 1+r 2-J
  have ex : (X:ℂ)=x := rfl
  have ey : (Y:ℂ)=conj x := by dsimp [x,Y,r,J]; rw [map_sub,map_add,map_add]
  have nx : x ∉ K := by
    intro hx; apply nc
    constructor
    · change IsAlgebraic K X; rw [show X=algebraMap K Ω (⟨x,hx⟩ : K) from Subtype.ext ex]; exact isAlgebraic_algebraMap _
    · change IsAlgebraic K Y; rw [show Y=algebraMap K Ω (⟨conj x,const_conj hx⟩ : K) from Subtype.ext ey]; exact isAlgebraic_algebraMap _
  have eq' : OnUnit x (conj x) A B := by
    change (x-(A:ℂ))*(conj x-(B:ℂ))=1; rw [← ey,← ex]; exact congrArg Subtype.val eq
  have bar := real_graph_center A B nx eq'
  exact ⟨A,A.2,(unit_iff ..).mpr (bar ▸ eq')⟩

end
end Audit104.ThreeCarriers
