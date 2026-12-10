import Submission.PacketPeel17
import Submission.PacketNet5

/-! Growing balanced three-plus-one primary subdiagrams give a *single* family
of approximable roots with unbounded dense exact nodes. Site indices in this
family are literally subtypes of the original role projections. -/
namespace Erdos101.PacketFamily
open Finset NormLimit17 PacketNet WebPeel17
open scoped Classical
noncomputable section

private lemma vol_le {N : ℕ} (f : Fin 4 → ℕ) (hf : ∀i,f i≤N) :
    Real.sqrt ((∏i, f i : ℕ):ℝ) ≤ (N:ℝ)^2 := by
  apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  exact_mod_cast (show (∏i,f i)≤(N^2)^2 by
    calc _ ≤ ∏_:Fin 4,N := prod_le_prod' (fun i _ => hf i)
         _ = _ := by simp; ring)

universe u
/-- A label of `PacketNet.Active (pt r) (B r) i` retains its original value, so
any primary realization is simply pulled back by `Subtype.val`. No information
about equality of primary labels or active marked edges is lost here. -/
theorem exact_family {R : Type u} {E V : R → Type} [∀r,Fintype (V r)] [∀r,Nonempty (V r)]
    (S : (r:R)→Finset (E r)) (pt : (r:R)→Fin 4→E r→V r) (κ : ℝ) (hk : 0<κ) (d : ℕ)
    (grow : ∀n:ℕ,∃r:R,n≤Fintype.card (V r))
    (pair : ∀r i j, i≠j → Set.InjOn (fun e => (pt r i e,pt r j e)) (S r))
    (bal : ∀r G, 0<G → BalancedAt (S r) (pt r) κ G d) :
    ∃ B : (r:R)→Finset (E r), (∀r,B r⊆S r) ∧
    ∃ D : Roots (fun r => ↥(B r)) (fun r i => Active (pt r) (B r) i),
      D.pt = (fun r i => mark (pt r) (B r) i) ∧
      (∀r q, D.fixed r q ↔ q.1=Fin.last 3) ∧ (∀r q,D.target r q=0) ∧ Apart D ∧
      ∃ η : ℝ, 0<η ∧ ∀n:ℕ,∃x:Node (fun r => ↥(B r)), n ≤ x.marks.card ∧ Nonempty (Exact D x) ∧
        ∀i,η*((labels D x i).card:ℝ)^2 ≤ x.marks.card := by
  obtain ⟨K,hK,chooseK⟩ := packet_root κ hk
  obtain ⟨w,hw,peel⟩ := exact_of_three.{u,0,0} (2*K) (by linarith)
  obtain ⟨s,_,hs,h8,chooseC⟩ := chooseK w hw
  obtain ⟨C,root⟩ := chooseC d
  choose B hB τ safe count a using (fun r => root (S r) (pt r) (pair r) (bal r))
  let D : Roots (fun r => ↥(B r)) (fun r i => Active (pt r) (B r) i) := {
    pt := fun r i => mark (pt r) (B r) i
    pair := fun r i j hij => mark_pair (pt r) (hB r) (pair r i j hij)
    K := fun r q => disk (τ r) s q.1
    compact := fun r q => disk_compact ..
    fixed := fun _ q => q.1=Fin.last 3
    target := fun _ _ => 0
    approx := a }
  have apart : Apart D := by
    intro r p q hpq x hx y hy he; subst y
    have H := disk_sep (by linarith only [hK] : 0≤K) (safe r) h8 hpq hx hy
    norm_num at H
  have three : Three D (2*K) w := by
    intro r; refine ⟨τ r,?_,?_,?_,?_⟩
    · intro i p h z hz
      change z∈disk (τ r) s p.1 at hz; rw [h] at hz
      refine ⟨disk_bound hK (safe r) (hs.trans (min_le_left ..)) hz,?_⟩
      have hnear : dist z (center (τ r) i.castSucc) ≤ s := hz
      rw [center_first,dist_eq_norm] at hnear
      exact hnear.trans (hs.trans (min_le_right ..))
    · intro i j hij p q hp hq x hx y hy
      exact disk_sep (by linarith only [hK]) (safe r) h8 (by rw [hp,hq]; exact (Fin.castSucc_injective 3).ne hij) hx hy
    · intro i; linarith only [((safe r).1 i).1,hK]
    · intro i j hij; have h := (safe r).2 i j hij; rw [dist_eq_norm] at h; linarith [h]
  have hg (n:ℕ) : ∃r, n≤Fintype.card ↥(B r) ∧
      (1/(C+1:ℝ))*Real.sqrt ((∏i, Fintype.card (Active (pt r) (B r) i):ℕ):ℝ) ≤ Fintype.card ↥(B r) := by
    obtain ⟨r,hr⟩ := grow ((C+1)*n)
    have h0 : (C+1)*n ≤ C*(B r).card := hr.trans ((Nat.le_self_pow (by decide : 2≠0) _).trans (count r))
    use r; rw [Fintype.card_coe]; constructor
    · by_contra! hh
      have hx := Nat.mul_le_mul_left C hh.le
      rw [Nat.add_mul,one_mul] at h0; omega
    · have hz := vol_le (N:=Fintype.card (V r)) (fun i => Fintype.card (Active (pt r) (B r) i)) (fun _ => Fintype.card_subtype_le _)
      rw [one_div,← div_eq_inv_mul,div_le_iff₀ (by positivity)]
      refine hz.trans ?_
      have hcount : (Fintype.card (V r):ℝ)^2 ≤ C*(B r).card := by exact_mod_cast count r
      nlinarith [Nat.cast_nonneg (α:=ℝ) (B r).card]
  exact ⟨B,hB,D,rfl,fun _ _ => Iff.rfl,fun _ _ => rfl,apart,peel D apart three (1/(C+1:ℝ)) (by positivity) hg⟩


open EuclideanGeometry
/-- Terminal one-parallel-carrier exclusion, restricted to the natural-indexed
families needed for extracting a uniform finite threshold. -/
def NoExact : Prop := ∀ {E : ℕ→Type} {P : ℕ→Fin 4→Type}
    [∀t,Fintype (E t)] [∀t i,Fintype (P t i)] (D : Roots E P), Apart D →
    (∀t p,D.fixed t ⟨Fin.last 3,p⟩) → (∀t p,D.target t ⟨Fin.last 3,p⟩=0) →
    ∀ (q : (t:ℕ)→(i:Fin 4)→P t i→ℝ²) (X : ℕ→Set ℝ²), (∀t, NonCollinearFor 5 (X t)) →
    (∀t i, Function.Injective (q t i)) → (∀t e i,q t i (D.pt t i e)∈X t) →
    (∀t e,Function.Injective (fun i => q t i (D.pt t i e))) →
    (∀t e, Collinear ℝ (Set.range (fun i => q t i (D.pt t i e)))) →
    ∀η:ℝ,0<η → (∀n:ℕ,∃x:Node E, n≤x.marks.card ∧ Nonempty (Exact D x) ∧
      ∀i,η*((labels D x i).card:ℝ)^2 ≤ x.marks.card) → False

/-- The primary diagram may be entirely unrelated to any of the varying complex
drawings in `BalancedAt`. No disjointness of different role ranges is required. -/
def AntiBalanced : Prop := ∀κ:ℝ,0<κ → ∀d:ℕ,∃N:ℕ,∀{E V:Type} [Fintype V]
    (S:Finset E) (pt:Fin 4→E→V) (q:V→ℝ²), N≤Fintype.card V →
    Function.Injective q → NonCollinearFor 5 (Set.range q) →
    (∀e∈S,Function.Injective (fun i => pt i e)) →
    (∀e∈S,Collinear ℝ (Set.range (fun i => q (pt i e)))) →
    (∀i j,i≠j → Set.InjOn (fun e => (pt i e,pt j e)) S) →
    ¬ (∀G:ℝ,0<G → BalancedAt S pt κ G d)

theorem anti_balanced (endgame : NoExact) : AntiBalanced := by
  intro κ hk d
  by_contra! bad
  choose E V ft S pt q large qi cap dist col pair hall using (fun n:ℕ => bad (n+1))
  let fi : (n:ℕ)→Fintype (V n) := ft
  let ne : (n:ℕ)→Nonempty (V n) := fun n => Fintype.card_pos_iff.mp (Nat.zero_lt_succ n |>.trans_le (large n))
  obtain ⟨B,hB,D,hpt,fixS,targ,A,η,heta,hex⟩ := exact_family S pt κ hk d
    (fun n => ⟨n, (Nat.le_succ _).trans (large _)⟩) pair hall
  let q' (t:ℕ)(i:Fin 4)(s:Active (pt t) (B t) i) := q t s
  have agree (t:ℕ)(i:Fin 4)(e:B t) : q' t i (D.pt t i e)=q t (pt t i e) := by rw [hpt]; rfl
  apply endgame D A (fun t p => (fixS t _).mpr rfl) (fun t p => targ t _) q' (fun t => Set.range (q t)) cap
    (fun t i => (qi t).comp Subtype.val_injective) (fun t e i => Set.mem_range_self _) _ _ η heta hex
  · intro t e; simp only [agree]; exact (qi t).comp (dist t e (hB t e.prop))
  · intro t e; simp only [agree]; exact col t e (hB t e.prop)

end
end Erdos101.PacketFamily


