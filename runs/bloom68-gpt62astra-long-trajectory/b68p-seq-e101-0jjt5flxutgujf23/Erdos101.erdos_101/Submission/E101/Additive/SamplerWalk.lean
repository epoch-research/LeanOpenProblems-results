import Submission.E101.Additive.SamplerCorners
import Submission.E101.Additive.SamplerField

/-! # Iterated triangle displacements with freely variable field steps

Count genuine `(step tuple, start tuple)` pairs; at each stage keep *many*
steps with many common starts. Do not pin a step merely by finding a single
large fiber: that would invalidate a subsequent genericity test.
-/
noncomputable section
open Finset Matrix
open scoped Classical Pointwise
namespace E101.Terminal.Sampler

structure WalkBoxes {m r : ℕ} (C : ℕ) (B : Finset ℝ) (u v : Fin r → Fin m → ℝ) : Prop where
  plus : (B+B).card ≤ C*B.card
  minus : (B-B).card ≤ C*B.card
  offsets : ∀ i, ∃ S : Finset (Fin m → ℝ), S.card ≤ C*B.card^m ∧
    ∀ a ∈ cube B m, ∀ x ∈ B, ∀ y ∈ B, a-x • u i-y • v i ∈ S

/-- The expansion budget is chosen only from the algebraic scalar and the
fixed list of displacements, before the side or the assigned set. -/
theorem walk_geometry {t : ℝ} (alg : IsIntegral ℚ t) {m r : ℕ} (u v : Fin r → Fin m → ℝ)
    (hu : ∀ i j, u i j ∈ Coeff t) (hv : ∀ i j, v i j ∈ Coeff t) :
    ∃ C : ℕ, 0 < C ∧ ∀ L, 0 < L → WalkBoxes C (powerBox t (minpoly ℚ t).natDegree L) u v := by
  choose c _ hc using fun i j => offset_coordinate alg (hu i j) (hv i j)
  obtain ⟨a,_,ha⟩ := offset_coordinate alg ((Coeff t).neg_mem (Coeff t).one_mem) (Coeff t).zero_mem
  obtain ⟨b,_,hb⟩ := offset_coordinate alg (Coeff t).one_mem (Coeff t).zero_mem
  let C := a+b+(∑ i, ∏ j, c i j)+1
  refine ⟨C,Nat.succ_pos _,?_⟩
  intro L hL
  let B := powerBox t (minpoly ℚ t).natDegree L
  have zero : 0 ∈ B := by
    refine mem_image.mpr ⟨fun _ => (⟨0,hL⟩ : Fin L),mem_univ _,?_⟩; simp [digit]
  obtain ⟨P,pc,pin⟩ := ha L hL
  obtain ⟨N,nc,nin⟩ := hb L hL
  constructor
  · have sub : B+B ⊆ P := by
      intro w hw; obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hw; simpa using pin x hx y hy 0 zero
    exact (card_le_card sub).trans (pc.trans (Nat.mul_le_mul_right _ (by dsimp [C]; omega)))
  · have sub : B-B ⊆ N := by
      intro w hw; obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hw; simpa using nin x hx y hy 0 zero
    exact (card_le_card sub).trans (nc.trans (Nat.mul_le_mul_right _ (by dsimp [C]; omega)))
  intro i
  choose S sz works using fun j => hc i j L hL
  refine ⟨Fintype.piFinset S,?_,?_⟩
  · have ci := single_le_sum (f := fun i => ∏ j, c i j) (fun _ _ => Nat.zero_le _) (mem_univ i)
    calc _ = ∏ j, (S j).card := Fintype.card_piFinset ..
         _ ≤ ∏ j, c i j*B.card := prod_le_prod' fun j _ => sz j
         _ ≤ C*B.card^m := by rw [prod_mul_distrib]; simp only [prod_const,card_univ,Fintype.card_fin]; gcongr; dsimp [C]; omega
  · intro z hz x hx y hy; apply Fintype.mem_piFinset.mpr
    intro j; simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_comm x,mul_comm y] using
      works j (z j) (mem_cube.mp hz j) x hx y hy

variable {G : Type*} [AddCommGroup G] [Module ℝ G]

/-- `3^r` displacements, all based at one actual start, with one scalar for
both sides of each triangle. -/
def Displacement {r : ℕ} (u v : Fin r → G) (h : Fin r → ℝ) (w : Fin r → Fin 3) : G :=
  ∑ i, h i • ![0,u i,v i] (w i)

def walks {r : ℕ} (A : Finset G) (H : Finset ℝ) (u v : Fin r → G) :=
  (cube H r ×ˢ A).filter fun p => ∀ w, p.2+Displacement u v p.1 w ∈ A

theorem mem_walks {r : ℕ} {A : Finset G} {H : Finset ℝ} {u v : Fin r → G} {p : (Fin r → ℝ) × G} :
    p ∈ walks A H u v ↔ p.1 ∈ cube H r ∧ p.2 ∈ A ∧ ∀ w, p.2+Displacement u v p.1 w ∈ A := by
  simp only [walks,mem_filter,mem_product,and_assoc]

/-- A uniform supersaturation bound for any fixed number of triangles. -/
theorem walk_mass (m r C : ℕ) (hC : 0 < C) : ∀ K : ℕ, 0 < K → ∃ Q : ℕ, 0 < Q ∧
    ∀ (B : Finset ℝ) (A : Finset (Fin m → ℝ)) (u v : Fin r → Fin m → ℝ),
    WalkBoxes C B u v → 0 < B.card → A ⊆ cube B m → B.card^m ≤ K*A.card →
    B.card^r*B.card^m ≤ Q*(walks A (B-B) u v).card := by
  induction r with
  | zero =>
    intro K hK; refine ⟨K,hK,?_⟩; intro B A u v _ _ _ mass
    rw [pow_zero,one_mul]; refine mass.trans (Nat.mul_le_mul_left _ ?_)
    apply card_le_card_of_injOn (fun s => (Fin.elim0,s))
    · intro s hs; exact mem_walks.mpr ⟨mem_cube.mpr (fun i => i.elim0),hs,fun w => by simpa [Displacement] using hs⟩
    · exact fun _ _ _ _ e => congrArg Prod.snd e
  | succ r ih =>
    intro K hK
    obtain ⟨q,q0,one⟩ := triangle_mass (G := Fin m → ℝ) C K hC hK
    obtain ⟨P,hP,ind⟩ := ih (2*q*C) (by positivity)
    refine ⟨(2*q)*P,by positivity,?_⟩
    intro B A u v geo b0 sub mass
    let H := B-B
    let X (h : ℝ) := A.filter fun s => s+h • u 0 ∈ A ∧ s+h • v 0 ∈ A
    have sizeX (h : ℝ) : (X h).card ≤ B.card^m := (card_filter_le ..).trans ((card_le_card sub).trans_eq (card_cube ..))
    obtain ⟨S,sc,offsets⟩ := geo.offsets 0
    have e := one (B.card^m) A S B (u 0) (v 0) b0 mass sc geo.plus (fun a ha => offsets a (sub ha))
    have total : (triWords A H (u 0) (v 0)).card = H.sum (fun h => (X h).card) := by
      calc _ = ∑ h ∈ H, (A.filter fun s => s+h • u 0 ∈ A ∧ s+h • v 0 ∈ A).card := by
              simp only [triWords,card_eq_sum_ones,sum_filter,sum_product_right]
              apply sum_congr rfl; intro h _; apply sum_congr rfl; intro s _
              split_ifs <;> rfl
           _ = _ := rfl
    rw [total,mul_comm (B.card^m)] at e
    obtain ⟨J,hJ,jmass,good⟩ := popular H (fun h => (X h).card) (Nat.pow_pos b0) hC geo.minus (fun h _ => sizeX h) e
    let ul := Fin.tail u; let vl := Fin.tail v
    have tail : WalkBoxes C B ul vl := ⟨geo.plus,geo.minus,fun i => geo.offsets i.succ⟩
    let sites h := walks (X h) H ul vl
    have many (h) (hh : h ∈ J) := ind B (X h) ul vl tail b0 ((filter_subset ..).trans sub) (good h hh)
    have incl : (J.sigma sites).card ≤ (walks A H u v).card := by
      apply card_le_card_of_injOn (fun p : Σ _ : ℝ, (Fin r → ℝ) × (Fin m → ℝ) => (Fin.cons p.1 p.2.1,p.2.2))
      · rintro ⟨h,hs,s⟩ hp
        obtain ⟨hj,hm⟩ := mem_sigma.mp hp
        obtain ⟨hsteps,sa,ok⟩ := mem_walks.mp hm
        refine mem_walks.mpr ⟨mem_cube.mpr (Fin.cases (hJ hj) (fun i => mem_cube.mp hsteps i)),(mem_filter.mp sa).1,?_⟩
        intro w
        obtain ⟨base,e₁,e₂⟩ := mem_filter.mp (ok (Fin.tail w))
        rw [Displacement,Fin.sum_univ_succ]
        change s+(h • ![0,u 0,v 0] (w 0)+Displacement ul vl hs (Fin.tail w)) ∈ A
        rw [add_comm (h • _),←add_assoc]
        generalize w 0 = j
        fin_cases j
        · simpa using base
        · exact e₁
        · exact e₂
      · rintro ⟨h,hs,s⟩ _ ⟨b,bs,x⟩ _ eqn
        obtain ⟨f,rfl⟩ := Prod.mk.inj eqn
        obtain rfl := congrFun f 0
        have : hs=bs := funext fun i => congrFun f i.succ
        subst bs; rfl
    have mids : J.card*(B.card^r*B.card^m) ≤ P*(J.sigma sites).card := by
      rw [card_sigma,mul_sum]; calc _ = ∑ _ ∈ J, B.card^r*B.card^m := by simp
                                    _ ≤ _ := sum_le_sum many
    calc _ = B.card*(B.card^r*B.card^m) := by ring
         _ ≤ ((2*q)*J.card)*(B.card^r*B.card^m) := Nat.mul_le_mul_right _ jmass
         _ = (2*q)*(J.card*(B.card^r*B.card^m)) := by ring
         _ ≤ (2*q)*(P*(walks A H u v).card) := Nat.mul_le_mul_left _ (mids.trans (Nat.mul_le_mul_left _ incl))
         _ = _ := by ring

end E101.Terminal.Sampler
