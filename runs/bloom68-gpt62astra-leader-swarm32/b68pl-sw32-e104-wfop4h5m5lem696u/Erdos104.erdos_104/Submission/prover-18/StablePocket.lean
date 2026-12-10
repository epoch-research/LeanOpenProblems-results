import Submission.SnapshotPocket

/-! # A single robust roster on cofinally many genuine ordinary snapshots -/

noncomputable section
namespace Erdos104.StablePocket
open Finset Filter SnapshotCore CircleJacobian MarkedPocket
variable {E I : Type*} [Fintype I] [DecidableEq I] [Fintype E]

/-- The actual many-bright output of the snapshot scheduler, with ghost/value coordinates
permitted to depend on the ordinary snapshot but all marks native. -/
def Fold (s : SnapshotCore.Shot E I) (n J k : ℕ) : Prop :=
  ∃ (g : I → Pt ℝ) (col : I → Fin 3) (w : Fin 3) (V : Finset E),
    n^2 ≤ 324*(16*J)^2*k*V.card ∧ ∀ e∈V, s.foldedFlag g w e ∧ ∀ v,col (s.idx e v)=v

/-- The same robust selection, including its bijection with a linear triple pattern, is
used at EVERY time in this cofinal subsequence. The root masks need not contain all
rows at other times. -/
structure Run (f : ℕ → SnapshotCore.Shot E I) (idx : E → Fin 3 → I) (n J k : ℕ) where
  cut : ℕ → ℕ
  mono : StrictMono cut
  fixed : ∀t, (f (cut t)).idx=idx
  admiss : Finset I
  pool : Finset E
  sel : MarkedPocket.Selection (MarkedPocket.slots idx) pool admiss n (12*J)
  clean : ∀t, sel.O ⊆ SnapshotCore.induced (f (cut t)).cleanRows (f (cut t)).sites sel.U
  clear : ∀t, Disjoint sel.U ((f (cut t)).bright (n/(16*J*k)))

/-- Each frame is either folded or has a good core. Only two finite masks need be
frozen before selecting the robust roster; no assumptions about repeated centers or
matching the ghost coordinates across frames are required. -/
theorem stabilize (f : ℕ → SnapshotCore.Shot E I) (idx : E → Fin 3 → I) (fix : ∀t,(f t).idx=idx)
    {n J k : ℕ} (hJ : 0<J) (hk : 0<k) (hv : Fintype.card I ≤ n) (hsize : n^2 ≤ J*Fintype.card E)
    (hn : max (3*(16*J)^2) (4*(16*J*k)) ≤ n) :
    (∃ t,Fold (f t) n J k) ∨ Nonempty (Run f idx n J k) := by
  classical
  by_cases bad : ∃ t,Fold (f t) n J k
  · exact Or.inl bad
  right
  let Good (x : Finset I × Finset E) (t : ℕ) := Disjoint x.1 ((f t).bright (n/(16*J*k))) ∧
    x.2 ⊆ SnapshotCore.induced (f t).cleanRows (f t).sites x.1 ∧ n^2 ≤ 2*J*x.2.card
  have hall (t : ℕ) : ∃ x, Good x t := by
    obtain ⟨U,hU,hc,_⟩ | h := (f t).calibrated hJ hk hv hsize hn
    · exact ⟨(U,_),hU,Subset.rfl,hc⟩
    · exact (bad ⟨t,h⟩).elim
  obtain ⟨x,hx⟩ := frequently_exists.mp ((Eventually.of_forall hall : ∀ᶠt in atTop,∃ x, Good x t).frequently)
  obtain ⟨a,ha,hall⟩ := extraction_of_frequently_atTop hx
  have hn0 : 0<n := lt_of_lt_of_le (by positivity : 0<4*(16*J*k)) ((le_max_right _ _).trans hn)
  obtain ⟨s⟩ := (f (a 0)).select x.1 x.2 (hall 0).2.1 hn0 hv (hall 0).2.2
  have eq : 6*(2*J) = 12*J := by ring
  rw [fix (a 0),eq] at s
  refine ⟨⟨a,ha,fun _ => fix _,x.1,x.2,s,?_,fun t => (hall t).1.mono_left s.sites⟩⟩
  intro t e he
  have h := (hall t).2.1 (s.centers he)
  refine mem_filter.mpr ⟨(mem_filter.mp h).1,?_⟩
  intro i hi; apply s.incidence e he
  exact MarkedPocket.mem_slots.mpr (fix (a t) ▸ (f (a t)).mem_sites.mp hi)

namespace Run
variable {f : ℕ→SnapshotCore.Shot E I} {idx : E→Fin 3→I} {n J k : ℕ} (r : Run f idx n J k)

def snap (t : ℕ) := (f (r.cut t)).restrict r.sel.U r.sel.O (r.clean t)

lemma snap_idx (t : ℕ) : (r.snap t).idx=r.sel.localSlot := by
  funext e j; apply Subtype.ext; exact congrFun (congrFun (r.fixed t) (e:E)) j

lemma degree (t : ℕ) (i : r.sel.U) : r.sel.U.card ≤ (12*J)*((r.snap t).star i).card := by
  rw [snap,Shot.star_card]; exact (r.sel.slot_degree i).trans_eq (congrArg _ (congrArg card (by
    ext e; simp only [mem_filter,Shot.mem_sites,r.fixed t])))

/-- The compatibility of the fixed slot enumeration with active centers is an actual
pointwise fact; coordinates of all sites and centers remain the original labels. -/
@[simp] lemma pt (t : ℕ) (i : r.sel.U) : pts (r.snap t).x i = (f (r.cut t)).p i := rfl
@[simp] lemma center (t : ℕ) (e : r.sel.O) : (r.snap t).o e = (f (r.cut t)).o e := rfl

lemma sampler (t : ℕ) (i : r.sel.U) (T : Finset (↥r.sel.O)) (ht : T ⊆ (r.snap t).star i) :
    let s := f (r.cut t)
    Set.InjOn (fun e : r.sel.O => z (s.o e)) ↑T ∧ (∀ e∈T, ‖z (s.o e)-z (s.p i)‖=1) ∧
      ∀ w : ℂ, w≠z (s.p i) → (T.filter (fun e => ‖w-z (s.alt i e.1)‖=1)).card ≤ n/(16*J*k) :=
  (f (r.cut t)).sampler r.sel.U r.sel.O (r.clean t) i (disjoint_left.mp (r.clear t) i.2) T ht

/-- Positive native star length for the decoding and rank certificates, uniform over time. -/
def length := r.sel.U.card / (4*(12*J))

lemma length_spec (hJ : 0<J) (hn : 4*(12*J)^4 ≤ n) :
    0<r.length ∧ r.sel.U.card ≤ (8*(12*J))*r.length ∧
      ∀ t i,2*r.length+2 ≤ ((r.snap t).star i).card := by
  let D := 12*J
  have hd : 0<D := by dsimp [D]; positivity
  have h4 : 0<4*D := by positivity
  have h1 : (4*D) ≤ r.sel.U.card := by
    refine Nat.le_of_mul_le_mul_left (c:=D^3) ?_ (by positivity)
    calc D^3*(4*D) = 4*D^4 := by ring
      _ ≤ n := hn
      _ ≤ _ := r.sel.large
  have hL : 1≤r.length := by change 1 ≤ r.sel.U.card/(4*D); exact Nat.div_pos h1 h4
  have hu : r.sel.U.card ≤ (8*D)*r.length := by
    calc _ ≤ (4*D)*(r.length+1) := (Nat.lt_mul_div_succ _ h4).le
      _ ≤ (4*D)*(2*r.length) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  refine ⟨hL,hu,?_⟩; intro t i
  have bound : 4*D*r.length ≤ r.sel.U.card := Nat.mul_div_le ..
  have hh : 4*r.length ≤ ((r.snap t).star i).card := by
    refine Nat.le_of_mul_le_mul_left (c:=D) ?_ hd
    calc _ = 4*D*r.length := by ring
      _ ≤ _ := bound.trans (r.degree t i)
  omega

/-- Even after moving/rotating the coordinates, the same label slots yield the same
Jacobian *defect bound*, with integer constant independent of the number of sites. -/
theorem rank_of_idx (S : CircleJacobian.Snapshot r.sel.O r.sel.U) (hi : S.idx=r.sel.localSlot)
    (hJ : 0<J) (hn : 4*(12*J)^4 ≤ n) :
    2*r.sel.U.card ≤ S.Jac.rank + 384*(12*J) := by
  obtain ⟨hL,hu,hstar⟩ := r.length_spec hJ hn
  have hs (i) : S.star i=(r.snap 0).star i := by
    ext e; simp only [CircleJacobian.Snapshot.mem_star,hi,r.snap_idx]
  have hj := S.rank_jac _ hL (fun i => (hs i).symm ▸ hstar 0 i)
  simp only [Fintype.card_coe] at hj
  have hup : (r.sel.U.card:ℝ) ≤ (8*(12*(J:ℝ)))*r.length := by exact_mod_cast hu
  have hh : 48*r.sel.U.card/(r.length:ℝ) ≤ 384*(12*J) := by
    apply (div_le_iff₀ (by exact_mod_cast hL : 0<(r.length:ℝ))).mpr
    linarith
  have final : 2*(r.sel.U.card:ℝ) ≤ (S.Jac.rank:ℝ) + 384*(12*(J:ℝ)) := by linarith
  exact_mod_cast final

/-- Calibration of the *true* reflected-center cap to an arbitrarily prescribed
fraction of the native short star length. -/
lemma reflection_budget (c : ℕ) (hJ : 0<J) (hk : 16*c*(12*J)^4 ≤ k)
    (hn : 4*(12*J)^4 ≤ n) (hn2 : (16*J*k) ≤ n) (hk0 : 0<k) :
    c*(1+n/(16*J*k)) ≤ r.length := by
  let D := 12*J; have hd : 0<D := by dsimp [D]; positivity
  let B := n/(16*J*k)
  have hb : 1 ≤ B := Nat.div_pos hn2 (by positivity)
  have hcap : (16*c*D^4)*B ≤ n := by
    apply (Nat.mul_le_mul_right B hk).trans
    have aux : k≤16*J*k := Nat.le_mul_of_pos_left k (by positivity)
    exact (Nat.mul_le_mul_right B aux).trans (Nat.mul_div_le ..)
  have hl : n ≤ (8*D^4)*r.length := by
    apply r.sel.large.trans; calc D^3*r.sel.U.card ≤ D^3*((8*D)*r.length) :=
                                    Nat.mul_le_mul_left _ (r.length_spec hJ hn).2.1
                                 _ = _ := by ring
  have small : c*(2*B) ≤ r.length := by
    refine Nat.le_of_mul_le_mul_left (c:=8*D^4) ?_ (by positivity)
    calc _ = (16*c*D^4)*B := by ring
      _ ≤ _ := hcap.trans hl
  exact (Nat.mul_le_mul_left c (by omega : 1+B≤2*B)).trans small

end Run

def tune (J c : ℕ) := 16*c*(12*J)^4

def start (J c N₀ : ℕ) := max (max (3*(16*J)^2) (4*(16*J*tune J c))) (max (4*(12*J)^4) ((12*J)^3*N₀))

/-- Calibrate the orbit once: no folded times, or increasing times on which one indexed
linear robust subroster has the degree, actual ghost cap and Jacobian needed together. -/
theorem scheduled (f : ℕ→SnapshotCore.Shot E I) (idx : E→Fin 3→I) (fix : ∀t,(f t).idx=idx)
    (J c N₀ n : ℕ) (hJ : 0<J) (hc : 0<c) (hn : start J c N₀ ≤ n) (hv : Fintype.card I≤n)
    (he : n^2 ≤ J*Fintype.card E) : let k := tune J c; (∃ t,Fold (f t) n J k) ∨
    ∃ r : Run f idx n J k, N₀≤r.sel.U.card ∧ 0<r.length ∧
      r.sel.U.card≤(8*(12*J))*r.length ∧ c*(1+n/(16*J*k)) ≤ r.length ∧
      (∀ t i,2*r.length+2 ≤ ((r.snap t).star i).card) ∧
      ∀ S : CircleJacobian.Snapshot r.sel.O r.sel.U, S.idx=r.sel.localSlot →
        2*r.sel.U.card ≤ S.Jac.rank + 384*(12*J) := by
  let k := tune J c; have hk : 0<k := by dsimp [k,tune]; positivity
  let a := max (3*(16*J)^2) (4*(16*J*k)); let b := max (4*(12*J)^4) ((12*J)^3*N₀)
  change max a b≤n at hn
  obtain ⟨ha,hb⟩ := max_le_iff.mp hn; obtain ⟨hb,hN⟩ := max_le_iff.mp hb
  rcases stabilize f idx fix hJ hk hv he ha with h|r
  · exact Or.inl h
  right
  obtain ⟨r⟩ := r
  obtain ⟨hL,hu,hs⟩ := r.length_spec hJ hb
  have h4 := (le_max_right (3*(16*J)^2) (4*(16*J*k))).trans ha
  exact ⟨r,Nat.le_of_mul_le_mul_left (hN.trans r.sel.large) (by positivity),hL,hu,
    r.reflection_budget c hJ le_rfl hb (by omega) hk,hs,fun S hi => r.rank_of_idx S hi hJ hb⟩
end Erdos104.StablePocket
