import Submission.UpPrune
import Submission.UpFan
import Submission.UpStars

/-! Concentrated proper-factor-flat path families force the full two-apex expansion. -/
namespace E571.Up
noncomputable section
open Finset SimpleGraph Function
open scoped Classical

theorem heavy (P : Pattern) (k K j A B : ℕ) (hK : 1 ≤ K) (hj : 2 ≤ j) (hL : j ≤ k+1) :
    Heavy P k j K A B := by
  let n := Fintype.card P.V
  let m := n+1
  let r := room P k + n + 1
  let R := room P k + k + 3
  let D := R*(j+1)*(A*A)+R+1
  let C := gridC K (K^(j-1)) (2*B*A) m
  let M := max (4*D) ((r+n+2)*K^(j-1)*C)
  let d₀ := max (4*B*D*K^(j-1)) (2*gridQ (2*B*A) (K^(j-1))*m+1)
  refine ⟨M,d₀,?_⟩; intro V _ G _ d hn hd hdeg s c hw hl hf hden hrich
  have hd₁ := (le_max_left ..).trans hd
  have hd₂ := (le_max_right ..).trans hd
  have hdpos : 0 < d := by dsimp [d₀] at hd; omega
  obtain ⟨t,ht,htden,hcore⟩ := prune_paths (by omega) hd₁ (le_max_left ..) hdeg s hw hden hrich
  have hwt p (hp : p ∈ t) := hw p (ht hp)
  have hlt := hl.mono ht
  obtain ⟨a,X,Y,hX,hY,hca,hstar,hgrid⟩ := active_grid hn hj hK hd₂ hdeg t c hwt hlt (hf.mono ht) htden
  have hnX : X.Nonempty := card_pos.mp (by rw [hX]; exact Nat.succ_pos _)
  obtain ⟨x₀,hx₀⟩ := hnX
  have hxy y (hy : y ∈ Y) : M ≤ (fib s ends (x₀,y)).card := by
    obtain ⟨p,hp,hxy⟩ := mem_image.mp (hgrid _ hx₀ _ hy); exact hxy ▸ (hrich _ (ht hp)).le
  have hcount : (r+n+2)*(K*d)^(j-1) ≤ M*Y.card := calc
    _ = ((r+n+2)*K^(j-1))*d^(j-1) := by rw [mul_pow]; ring
    _ ≤ ((r+n+2)*K^(j-1))*(C*Y.card) := Nat.mul_le_mul_left _ hY
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (le_max_right ..)
  obtain ⟨E,hE,hwE,hstart,hclean⟩ := clean_paths hj (Nat.mul_pos (by omega) hdpos) hdeg s c hw hl X Y a x₀ hca (fun z hz => (hstar z hz).2) hxy hcount
  let U := X.erase x₀
  let L := insert a U
  obtain ⟨b,W,hb,hW,hfan⟩ := terminal_fan hj hdeg E x₀ Y L hwE hstart hclean hE
  have hU : n ≤ U.card := by rw [show U.card = X.card-1 from card_erase_of_mem hx₀,hX]; simp [m]
  have hxstar (x) (hx : x ∈ U) := (hstar x (mem_erase.mp hx).2).1
  let h := (k+1-j)/2
  have hpath (x) (hx : x ∈ U) (y) (hy : y ∈ Y) (Z : Finset V) (hZ : Z.card+2*h ≤ R) : Route G (j+2*h) x y Z :=
    pivot hj hwt (fun _ hp => hlt.simple hp) (hf.mono ht) hcore (by dsimp [D]; omega) (by dsimp [D]; omega) h (hgrid x (mem_erase.mp hx).2 y hy) Z hZ
  have hpar : j+2*h = k+1 ∨ j+2*h+1 = k+1 := by dsimp only [h]; omega
  rcases hpar with hpar|hpar
  · obtain ⟨w,hw⟩ := card_pos.mp (show 0 < W.card by omega)
    let T := Y.filter (fun y => G.Adj w y ∧ y ∉ L)
    have htips : r < T.card := (hfan w hw).2.2
    apply stars_force a w U T hU (by change n ≤ T.card; dsimp only [r] at htips; omega) hxstar
      (fun y hy => (mem_filter.mp hy).2.1) (hfan w hw).2.1 (fun y hy => (mem_filter.mp hy).2.2)
    intro x hx y hy Z hZ; rw [← hpar]; exact hpath x hx y (mem_filter.mp hy).1 Z (by dsimp [R]; omega)
  · apply stars_force a b U W hU hW.le hxstar (fun w hw => (hfan _ hw).1) hb (fun w hw => (hfan _ hw).2.1)
    intro x hx w hw Z hZ
    let T := Y.filter (fun y => G.Adj w y ∧ y ∉ L)
    have htips : r < T.card := (hfan w hw).2.2
    obtain ⟨y,hy,hyn⟩ := exists_mem_notMem_of_card_lt_card (s := Z) (t := T) (by dsimp only [r] at htips; omega)
    have hr := hpath x hx y (mem_filter.mp hy).1 (insert w Z) (by dsimp only [R]; have := card_insert_le w Z; omega)
    have hwx : w ≠ x := fun eq => (hfan _ hw).2.1 (eq ▸ mem_insert_of_mem hx)
    rw [← hpar]; exact hr.snoc (mem_filter.mp hy).2.1.symm hwx hyn
end
end E571.Up
