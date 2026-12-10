import Submission.TwinCount
import Submission.TwinPhysical
/-! Paired circumcircles. -/
namespace Erdos104.TwinPower
open Finset TwinRows TwinCount TwinBoxes
attribute [local instance low] Classical.propDecidable
noncomputable section
def Names (J : ℕ) : Prop := ∀ {n K L : ℕ}, 0<K → K≤n →
  ∀ (Q : Finset ℂ) (a b c r : Q → ℂ) (x : ℂ → ℂ),
    (univ.image a).card ≤ n → (univ.image b).card ≤ n → (univ.image c).card ≤ n →
    TwinPhysical.Marks a b c r x → n^2 ≤ L*Q.card →
    ∃ l s : ℂ→ℕ, (⟨a,b,c,l,s⟩ : TwinBoxes.Layout Q ℂ ℂ ℂ ℕ ℕ).Bounds univ n K J L
private def k (J C d j : ℕ) := 1+192*(M J j)^2+C*(256*(M J j)^3+1)^d
private def cap (J C d j : ℕ) :=
  4*j*(k J C d j)^2 * (1*2*TwinCount.S*19) * (1+(k J C d j)^2)^TwinCount.S * J
private def stop (J C d j : ℕ) := 1+k J C d j+cap J C d j
private theorem card_inst {E A : Type*} {s : Finset E} {f : E→A} {n : ℕ} {q r : DecidableEq A}
    (h : (@Finset.image E A q f s).card ≤ n) : (@Finset.image E A r f s).card ≤ n := by
  rwa [← Subsingleton.elim q r]
private theorem sub_inst {E A : Type*} {s : Finset E} {f : E→A} {W : Finset A} {q r : DecidableEq A}
    (h : @Finset.image E A q f s ⊆ W) : @Finset.image E A r f s ⊆ W := by
  rwa [← Subsingleton.elim q r]
private theorem exit (J C d : ℕ) (names : Names J) (one : F96SupportLift.OnePower TwinCount.H C d)
    {n j : ℕ} (large : stop J C d j ≤ n) (Q : Finset ℂ) (a b c r : Q → ℂ) (x : ℂ→ℂ)
    (ha : (univ.image a).card ≤ n) (hb : (univ.image b).card ≤ n) (hc : (univ.image c).card ≤ n)
    (hx : Set.InjOn x (univ.image c)) (hr : Function.Injective r) (marks : TwinPhysical.Marks a b c r x) :
    j*Q.card ≤ n^2 := by
  classical
  by_contra! den
  let K := k J C d j
  have hK : 0<K := by dsimp [K,k]; omega
  have hKn : K≤n := by dsimp [stop] at large; unfold K; omega
  obtain ⟨l,s,hnames⟩ := names hK hKn Q a b c r x ha hb hc marks den.le
  let D := TwinPhysical.D Q a b c r x
  let B := TwinPhysical.layout D l s
  let G : Finset Q := univ
  have bound : B.Bounds G n K J j := TwinPhysical.bounds_of_raw _ _ hnames
  obtain ⟨X,cert⟩ := bound.exists_boxes
  let σ := B.σ G
  let W (i : ℕ×ℕ) := B.aPart G i.1
  have realD : D.Actual G := TwinPhysical.actual hr marks
  let m := R J j*K
  have km : K ≤ m := Nat.le_mul_of_pos_left K (R_pos ..)
  have roomy : 192*(M J j)^2 < m := (show _ < K by dsimp [K,k]; omega).trans_le km
  have ready : C*(256*(M J j)^3+1)^d ≤ m := (show _ ≤ K by dsimp [K,k]; omega).trans km
  have tests (i : ℕ × ℕ) (hi : i ∈ X) : Nonempty (D.Tester (σ i) TwinCount.xy TwinCount.H) := by
    obtain ⟨han,hbn,hcn⟩ := cert.role_cards hi
    exact (realD.mono (B.σ_subset G i)).exists_dense_tester _ _ (M_pos ..) roomy (card_inst han) (card_inst hbn) (card_inst hcn) (cert.dense i hi)
      (TwinPhysical.a_support_power (r:=r) (x:=x) one marks.ordinary (σ i) han hbn hcn ready)
  have charged := TwinCount.family_bound X realD σ (fun i _ => B.σ_subset G i) (B.menu G) W
    (fun _ hi => cert.list_mem hi) (fun i _ => sub_inst (B.a_support G i)) tests 1 (fun e _ => B.users_le_one G X e)
    (TwinPhysical.mate_injOn hx G) (TwinPhysical.mate_ne marks G) (TwinPhysical.fst_injOn G)
  have cost : (∑ w∈B.menu G,(1+w.card^2)^TwinCount.S) ≤ (B.menu G).card*(1+K^2)^TwinCount.S := calc
    _ ≤ ∑ _∈B.menu G,(1+K^2)^TwinCount.S := sum_le_sum (fun w hw => by have := cert.menu_width w hw; gcongr)
    _ = _ := by simp
  have names_le : (B.menu G).card ≤ J*n := (Nat.le_mul_of_pos_left _ hK).trans cert.menu_budget
  have nn : 0<n := hK.trans_le hKn
  have geo : n*n ≤ n * cap J C d j := calc
    _ ≤ 4*j*K^2*X.card := by simpa only [sq] using cert.many
    _ ≤ 4*j*K^2*(1*2*TwinCount.S*19*((B.menu G).card*(1+K^2)^TwinCount.S)) := Nat.mul_le_mul_left _ (charged.trans (Nat.mul_le_mul_left _ cost))
    _ ≤ 4*j*K^2*(1*2*TwinCount.S*19*((J*n)*(1+K^2)^TwinCount.S)) := by gcongr
    _ = _ := by change _=n*(4*j*K^2*(1*2*TwinCount.S*19)*(1+K^2)^TwinCount.S*J); ring
  have bad := Nat.le_of_mul_le_mul_left geo nn
  dsimp only [stop] at large
  omega
private def Poly (f : ℕ→ℕ) := ∃ C d : ℕ, ∀j, f j≤C*(j+1)^d
private theorem Poly.const (a : ℕ) : Poly (fun _ => a) := ⟨a,0,by simp⟩
private theorem Poly.var : Poly id := ⟨1,1,by simp⟩
private theorem Poly.add {f g} (hf : Poly f) (hg : Poly g) : Poly (fun j=>f j+g j) := by
  obtain ⟨C,d,hC⟩ := hf; obtain ⟨B,h,hB⟩ := hg
  refine ⟨C+B,d+h,fun j => (Nat.add_le_add (hC j) (hB j)).trans ?_⟩
  rw [add_mul]
  gcongr <;> omega
private theorem Poly.mul {f g} (hf : Poly f) (hg : Poly g) : Poly (fun j=>f j*g j) := by
  obtain ⟨C,d,hC⟩ := hf; obtain ⟨B,h,hB⟩ := hg
  refine ⟨C*B,d+h,fun j => (Nat.mul_le_mul (hC j) (hB j)).trans_eq ?_⟩
  rw [pow_add]; ring
private theorem Poly.pow {f} (hf : Poly f) (m : ℕ) : Poly (fun j=>f j^m) := by
  obtain ⟨C,d,hC⟩ := hf
  exact ⟨C^m,d*m,fun j => (Nat.pow_le_pow_left (hC j) m).trans_eq (by rw [mul_pow,pow_mul])⟩
private theorem poly_stop (J C d : ℕ) : Poly (stop J C d) := by
  have G : Poly (fun j => j+1) := Poly.var.add (Poly.const 1)
  have hR : Poly (R J) := ((Poly.const 8).mul G).mul (Poly.const (J+1))
  have hM : Poly (M J) := (hR.pow 2).mul ((((Poly.const 4).mul Poly.var).add (Poly.const 1)).mul (Poly.const ((J+1)^2)))
  have hm : Poly (k J C d) := ((Poly.const 1).add ((Poly.const 192).mul (hM.pow 2))).add
    ((Poly.const C).mul ((((Poly.const 256).mul (hM.pow 3)).add (Poly.const 1)).pow d))
  have hp : Poly (cap J C d) := (((((Poly.const 4).mul Poly.var).mul (hm.pow 2)).mul (Poly.const (1*2*TwinCount.S*19))).mul
    (((Poly.const 1).add (hm.pow 2)).pow TwinCount.S)).mul (Poly.const J)
  exact ((Poly.const 1).add hm).add hp
theorem centerLaw_at {J C d : ℕ} (names : Names J) (one : F96SupportLift.OnePower TwinCount.H C d) :
    ∃ A e : ℕ, F96OrdinaryWall.CenterLaw A e := by
  obtain ⟨A,e,h⟩ := poly_stop J C d
  refine ⟨A,e,?_⟩
  intro n j hj hn Q a b c r x ha hb hc _ hx hr marks
  exact exit J C d names one ((h j).trans hn) Q a b c r x ha hb hc hx hr marks
theorem centerLaw {J : ℕ} (names : Names J) (one : ∀ H, ∃ C d, F96SupportLift.OnePower H C d) :
    ∃ A e : ℕ, F96OrdinaryWall.CenterLaw A e := by
  obtain ⟨C,d,h⟩ := one TwinCount.H
  exact centerLaw_at names h
end
end Erdos104.TwinPower
