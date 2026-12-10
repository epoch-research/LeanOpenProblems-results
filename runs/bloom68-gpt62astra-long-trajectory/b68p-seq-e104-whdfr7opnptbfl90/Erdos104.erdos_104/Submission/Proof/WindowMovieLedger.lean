import Submission.Proof.WindowMovieParcel

/-! Global accounting on actual complex abscissas. A pair is not charged for
running through a window; its finite complex meeting pool is shared by all
base equations, all branches, and all subdivisions. -/
namespace Research104.WindowMovie
noncomputable section
open Finset VerticalCut MesoPack FiberSweep
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 800000
variable {T : Table} {D t W B : ℕ} {C : Chart T D} {F : BaseData C t} {G : F.Atlas}

theorem global_tickets (S : ∀ i,Schedule F G i B W) (H : Name C × Name C → Finset ℂ) (cap : ∀ e,(H e).card≤2*D) :
    (∑ i,∑ j,(S i).P.tickets H j)≤2*D*Fintype.card (Name C)^2 := by
  let J := Σ i,(S i).Key
  let atJ (q : J) := (S q.1).P.x q.2
  have unique (k l : J) (x) (hk : x∈Set.range (atJ k)) (hl : x∈Set.range (atJ l)) : k=l := by
    obtain ⟨i,k⟩ := k; obtain ⟨j,l⟩ := l; obtain ⟨a,rfl⟩ := hk; obtain ⟨b,e⟩ := hl
    change (S j).P.x l b=(S i).P.x k a at e
    let u : Σ k : F.Index G,F.segment G k := ⟨⟨i,(S i).home k⟩,⟨a.val,(S i).segment k a.property⟩⟩
    let v : Σ k : F.Index G,F.segment G k := ⟨⟨j,(S j).home l⟩,⟨b.val,(S j).segment l b.property⟩⟩
    have uv : u=v := F.base_inj G (((S i).base k a).symm.trans (e.symm.trans ((S j).base l b)))
    obtain rfl : i=j := congrArg (fun w : Σ k : F.Index G,F.segment G k ↦ w.1.1) uv
    have same : (⟨k,a⟩ : Σ k,(S i).P.Dom k)=⟨l,b⟩ := (S i).P.inj e.symm
    exact congrArg (Sigma.mk i) (congrArg Sigma.fst same)
  let charges (e : Name C × Name C) (k : J) := (H e).filter (fun x ↦ x∈Set.range (atJ k))
  have bound (e) : (∑ k,(charges e k).card)≤2*D := by
    rw [←card_sigma]; apply (card_le_card_of_injOn (fun k : Σ _ : J,ℂ ↦ k.2) (fun k hk ↦ (mem_filter.mp (mem_sigma.mp hk).2).1) ?_).trans (cap e)
    rintro ⟨i,x⟩ hi ⟨j,y⟩ hj eq; change x=y at eq; cases eq; cases unique i j x (mem_filter.mp (mem_sigma.mp hi).2).2 (mem_filter.mp (mem_sigma.mp hj).2).2; rfl
  calc
    _ = ∑ k : J,∑ e,(charges e k).card := (Fintype.sum_sigma _).symm
    _ = ∑ e,∑ k : J,(charges e k).card := sum_comm
    _ ≤ ∑ _ : Name C × Name C,2*D := sum_le_sum (fun e _ ↦ bound e)
    _ = _ := by simp [pow_two]; ring

def uniform (D : ℕ) := (2+3*D)*(16+bThree)+4000*bThree+12*(bOne+608)+8*D+1

private theorem dominated (a b c d : ℕ) : a≤a+b+c+d+1 ∧ b≤a+b+c+d+1 ∧ c≤a+b+c+d+1 ∧ d≤a+b+c+d+1 := by omega
private theorem ten (l : ℕ) : 2*l+10≤10*(l+1) := by omega

theorem ledger {s : ℕ} (S : ∀ i,Schedule F G i B W) (H : Name C × Name C → Finset ℂ) (hp : ∀ e,(H e).card≤2*D)
    (sz : T.pins.card≤t*s^2) (cost : F.Costs s) (cnt : Fintype.card (F.Index G)≤12*(bOne+608)*s^2) :
    let n := t*s^2; let r := s^2; let U := uniform D
    (∑ i,(F.safe i).card)≤n^2 ∧ Fintype.card (Name C)≤2*n ∧ (∑ i,Fintype.card (S i).Key)≤B*U*r ∧
    (∑ i,cutFee D (F.d i) (F.L i))≤U*r ∧ (∑ i,∑ j,(S i).P.tickets H j)≤U*n^2 ∧ (∑ i,issueFee (F.d i) (F.L i))≤U*r^2 := by
  dsimp only
  have N := (name_count C).trans (Nat.mul_le_mul_left 2 sz)
  obtain ⟨u₂,u₄,u₁,u₃⟩ := dominated ((2+3*D)*(16+bThree)) (4000*bThree) (12*(bOne+608)) (8*D)
  change _≤uniform D at u₁ u₂ u₃ u₄
  refine ⟨(sum_le_sum (s := univ) fun i _ ↦ card_le_card (show F.safe i⊆F.marks i from (filter_subset ..).trans (filter_subset ..))).trans (F.marks_sum.trans (T.sites_le.trans (Nat.pow_le_pow_left sz 2))),N,?_,?_,?_,?_⟩
  · have h := sum_le_sum (s := univ) fun i _ ↦ (S i).count; rw [←sum_mul] at h
    have num : (∑ i,(G i).groups.card)=Fintype.card (F.Index G) := by simp only [BaseData.Index,Fintype.card_sigma,Fintype.card_coe]
    rw [num] at h; nlinarith only [h,Nat.mul_le_mul_right B (cnt.trans (Nat.mul_le_mul_right (s^2) u₁))]
  · have small (i) : cutFee D (F.d i) (F.L i)≤(2+3*D)*(F.d i*(F.L i+1)) := by
      dsimp only [cutFee]; nlinarith only [Nat.mul_le_mul_right D (F.dpos i),Nat.zero_le (F.d i),Nat.zero_le (D*F.d i*F.L i)]
    have h := sum_le_sum (s := univ) fun i _ ↦ small i; rw [←mul_sum] at h
    nlinarith only [h,Nat.mul_le_mul_left (2+3*D) cost.linear,Nat.mul_le_mul_right (s^2) u₂]
  · have h := (global_tickets S H hp).trans (Nat.mul_le_mul_left (2*D) (Nat.pow_le_pow_left N 2)); nlinarith only [h,Nat.mul_le_mul_right ((t*s^2)^2) u₃]
  · have small (i) : issueFee (F.d i) (F.L i)≤4000*(F.d i*(F.L i+1)^3) := by
      have h := Nat.pow_le_pow_left (ten (F.L i)) 3; unfold issueFee; nlinarith only [Nat.mul_le_mul_left (4*F.d i) h]
    have h := sum_le_sum (s := univ) fun i _ ↦ small i; rw [←mul_sum] at h
    nlinarith only [h,Nat.mul_le_mul_left 4000 cost.cubic,Nat.mul_le_mul_right ((s^2)^2) u₄]
end
end Research104.WindowMovie
