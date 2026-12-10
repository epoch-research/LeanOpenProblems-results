import Submission.Proof66.Work66.SidonShell
import Submission.Proof66.Work66.FarLow
import Submission.Proof66.Work66.Pair
import Submission.Proof66.Work66.Base

/-! For any later state, its live sites in a cell form a `B₂[g]` set; applying
the congruence-class interval bound and the low residue envelope controls the
conditional mean uniformly, even over windows that crop a field slot. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset
namespace E66.Layout.Far

theorem late_cell_fiber {L : Layout} {j g : ℕ} (v : L.State j) (B : Finset ℕ)
    (hj : L.J j ∣ L.D j)
    (hc : ∀ b∈B, L.cell j b=g)
    (hw : ∀ b∈B, L.want j b=v)
    (he : ∀ b∈B, L.eligible j b)
    (cap : ∀s∈L.active j,∀u<L.J j,∀v<L.J j,∀x y,((L.slot s).roots u v x y).card≤2)
    (n : ℕ) : ((B ×ˢ B).filter fun q => q.1+q.2=n).card ≤ 2^(L.active j).card := by
  classical
  let F := (B ×ˢ B).filter fun q => q.1+q.2=n
  have hF (q) (hq : q∈F) : q.1 ∈ B ∧ q.2 ∈ B ∧ q.1+q.2=n := by
    rcases mem_filter.mp hq with ⟨h,f⟩
    exact ⟨(mem_product.mp h).1, (mem_product.mp h).2, f⟩
  let A := F.image Prod.fst
  have hfit : ∀ a∈A, PairCell.Fit L j j n g v v a := by
    intro a ha
    rcases mem_image.mp ha with ⟨⟨x,y⟩,h,rfl⟩
    rcases hF (x,y) h with ⟨hx,hy,eq⟩
    change x+y=n at eq
    have hy' : n-x=y := by omega
    refine ⟨by omega, hc _ hx, hw _ hx, ?_, he _ hx, ?_⟩ <;> change _
    · change L.want j (n-x)=v
      rw [hy']; exact hw _ hy
    · change L.eligible j (n-x)
      rw [hy']; exact he _ hy
  have hcard : A.card = F.card := by
    apply card_image_of_injOn
    intro q hq z hz eq
    have e1 := (hF _ hq).2.2
    have e2 := (hF _ hz).2.2
    exact Prod.ext eq (by omega)
  rw [← hcard]
  simpa using PairCell.card_le_pow (L:=L) le_rfl hj hj A hfit
      (fun s hs => cap s (mem_inter.mp hs).1)

/-- Raw cardinal inequality before taking logarithmic shell weights. The single
unmatched lower or upper cropped slot can have arbitrary size. -/
theorem card_shell_sq {L : Layout} {i j X n g : ℕ} (v : L.State j) (hij : i ≤ j)
    (hbot : L.bot i ≤ L.bot j) (hi : L.J i ∣ L.D j) (hj : L.J j ∣ L.D j)
    (cap : ∀s∈Common L i j,∀u<L.J i,∀v<L.J j,∀x y,((L.slot s).roots u v x y).card≤2)
    (selfcap : ∀s∈L.active j,∀u<L.J j,∀v<L.J j,∀x y,((L.slot s).roots u v x y).card≤2)
    (E : Finset ℕ) (hE : ∀ a∈E, Fits L i j n v a)
    (hc : ∀ a∈E, L.cell j (n-a)=g) (hX : ∀ a∈E, X≤a ∧ a≤2*X) :
    E.card^2 ≤ (8^(Common L i j).card)^2 * (2^(L.active j).card * (2*(X/L.M (End L i j)+1)+1)) := by
  classical
  let f := fun a => (n-a)%L.M (End L i j)
  let K := 2^(L.active j).card*(2*(X/L.M (End L i j)+1)+1)
  have hK (r : ℕ) : ((E.filter (fun a => f a=r)).card)^2 ≤ K := by
    let F := E.filter (fun a => f a=r)
    let B := F.image (n-·)
    have hB (b) (hb : b∈B) : ∃ a∈E, n-a=b ∧ f a=r := by
      rcases mem_image.mp hb with ⟨a,ha,rfl⟩
      exact ⟨a,(mem_filter.mp ha).1,rfl,(mem_filter.mp ha).2⟩
    have hb (b) (hb : b∈B) : L.cell j b=g ∧ L.want j b=v ∧ L.eligible j b := by
      rcases hB b hb with ⟨a,ha,rfl,-⟩; exact ⟨hc a ha,(hE a ha).state,(hE a ha).right⟩
    have hcard : B.card = F.card := by
      apply card_image_of_injOn
      intro a ha a' ha' eq
      have := (hE a (mem_filter.mp ha).1).le_n
      have := (hE a' (mem_filter.mp ha').1).le_n
      change n-a=n-a' at eq
      omega
    change F.card^2≤K
    rw [← hcard]
    apply E66.SidonShell.card_sq_le B (r := r) (a:= n-2*X) (L.M_pos (End L i j))
    · intro b hb
      rcases hB b hb with ⟨a,ha,rfl,hr⟩; exact hr
    · intro b hb
      rcases hB b hb with ⟨a,ha,rfl,-⟩; have := hX a ha; omega
    · exact late_cell_fiber v B hj (fun b h => (hb b h).1) (fun b h => (hb b h).2.1)
        (fun b h => (hb b h).2.2) selfcap
  have eh := card_le_mul_card_image (f:=f) E (Nat.sqrt K) (fun r _ => Nat.le_sqrt.mpr (by simpa [sq] using hK r))
  have img := card_residue_image hij hbot hi hj E hE cap
  have e : E.card ≤ 8^(Common L i j).card * Nat.sqrt K := eh.trans (by simpa only [mul_comm (Nat.sqrt K)] using Nat.mul_le_mul_left (Nat.sqrt K) img)
  calc
    E.card^2 ≤ (8^(Common L i j).card * Nat.sqrt K)^2 := Nat.pow_le_pow_left e _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (by simpa [sq] using Nat.sqrt_le K)

/-- A compact bound useful for dyadically weighting by `P_i w`. The constant
2 comes only from rounding the quotient of two integers. -/
theorem card_shell {L : Layout} {i j X n g : ℕ} (v : L.State j) (hij : i ≤ j)
    (hbot : L.bot i ≤ L.bot j) (hi : L.J i ∣ L.D j) (hj : L.J j ∣ L.D j)
    (cap : ∀s∈Common L i j,∀u<L.J i,∀v<L.J j,∀x y,((L.slot s).roots u v x y).card≤2)
    (selfcap : ∀s∈L.active j,∀u<L.J j,∀v<L.J j,∀x y,((L.slot s).roots u v x y).card≤2)
    (E : Finset ℕ) (hE : ∀ a∈E, Fits L i j n v a)
    (hc : ∀ a∈E, L.cell j (n-a)=g) (hX : ∀ a∈E, X≤a ∧ a≤2*X) :
    (E.card:ℝ) ≤ 2 * 8^(Common L i j).card * 2^(L.active j).card * Real.sqrt (1+(X:ℝ)/L.M i) := by
  have h := card_shell_sq v hij hbot hi hj cap selfcap E hE hc hX
  let K := (Common L i j).card
  let Z := (L.active j).card
  have e : L.M i ≤ L.M (End L i j) := L.M_strictMono.monotone (le_max_right _ _)
  have he : 0 < (L.M i:ℝ) := by exact_mod_cast L.M_pos i
  have hx : (X/L.M (End L i j) : ℕ) * L.M i ≤ X :=
    (Nat.mul_le_mul_left _ e).trans (Nat.div_mul_le_self _ _)
  have hx' : ((X/L.M (End L i j):ℕ):ℝ) ≤ (X:ℝ)/L.M i := (le_div_iff₀ he).mpr (by exact_mod_cast hx)
  have h' : (E.card:ℝ)^2 ≤ ((8:ℝ)^K)^2 * ((2:ℝ)^Z * (2*(((X/L.M (End L i j):ℕ):ℝ)+1)+1)) := by exact_mod_cast h
  have p : (1:ℝ) ≤ 2^Z := one_le_pow₀ (by norm_num)
  have t : 0 ≤ (X:ℝ)/L.M i := by positivity
  have b : (2:ℝ)^Z * (2*(((X/L.M (End L i j):ℕ):ℝ)+1)+1) ≤ (2^Z)^2 * (4*(1+(X:ℝ)/L.M i)) := by
    calc
      _ ≤ (2:ℝ)^Z * (4*(1+(X:ℝ)/L.M i)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg ((2:ℝ)^Z - 1),p]) (by positivity)
  have hh := h'.trans (mul_le_mul_of_nonneg_left b (sq_nonneg _))
  have hh' : (E.card:ℝ)^2 ≤ (2*(8:ℝ)^K*(2:ℝ)^Z*Real.sqrt (1+(X:ℝ)/L.M i))^2 := by
    convert! hh using 1
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    ring
  exact le_of_sq_le_sq hh' (by positivity)

end E66.Layout.Far
