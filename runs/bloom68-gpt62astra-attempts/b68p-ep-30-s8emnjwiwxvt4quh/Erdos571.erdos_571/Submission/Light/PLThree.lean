import Submission.Light.PLNeg

/-! # Supply of light, oriented three-edge arms -/
namespace PP.PL
open Finset SimpleGraph Filter
noncomputable section
open Classical

abbrev Quad (V : Type) := (V×V) × (V×V) -- ((hub,mid),(direct,tip))
variable {V : Type} [Fintype V]

def arc (G : SimpleGraph V) (col : V → Bool) (b : Bool) := univ.filter (fun e : V×V => col e.1=b ∧ G.Adj e.1 e.2)

def raw3 (G : SimpleGraph V) (col : V → Bool) (b : Bool) := univ.filter (fun p : Quad V =>
  p.1 ∈ arc G col b ∧ p.2.1 ∈ (G.neighborFinset p.1.1).erase p.1.2 ∧ p.2.2 ∈ (G.neighborFinset p.1.2).erase p.1.1)

def left3 (p : Quad V) := (p.2.1,p.1.1,p.1.2)
def right3 (p : Quad V) := (p.1.1,p.1.2,p.2.2)
def stem (p : Quad V) := (p.2.1,p.1.1)
def rays (G : SimpleGraph V) (B : ℕ) (z x : V) := univ.filter (fun p : V×V =>
  G.Adj x p.1 ∧ G.Adj p.1 p.2 ∧ z≠p.1 ∧ x≠p.2 ∧ codeg G z p.1≤B ∧ codeg G x p.2≤B)

def good3 (G : SimpleGraph V) (col : V → Bool) (b : Bool) (B : ℕ) :=
  (raw3 G col b).filter (fun p => left3 p ∉ badTwo G B ∧ right3 p ∉ badTwo G B)

lemma good3_spec {G : SimpleGraph V} {col : V → Bool} {b : Bool} {B : ℕ} {p : Quad V}
    (h : p ∈ good3 G col b B) : col p.1.1=b ∧ G.Adj p.2.1 p.1.1 ∧ (p.1.2,p.2.2)∈rays G B p.2.1 p.1.1 := by
  simp only [good3,raw3,arc,mem_filter,mem_univ,true_and,mem_erase,G.mem_neighborFinset] at h
  obtain ⟨⟨⟨hcol,ha⟩,⟨hne,had⟩,hne',had'⟩,hl,hr⟩ := h
  refine ⟨hcol,had.symm,mem_filter.mpr ⟨mem_univ _,ha,had',hne,hne'.symm,?_,?_⟩⟩
  · exact le_of_not_gt (fun H => hl (mem_filter.mpr ⟨mem_univ _,hne,had.symm,ha,H⟩))
  · exact le_of_not_gt (fun H => hr (mem_filter.mpr ⟨mem_univ _,hne'.symm,ha,had',H⟩))

theorem arc_eq (G : SimpleGraph V) (col : V → Bool) (b : Bool) (hp : Proper G col) :
    (arc G col b).card=G.edgeFinset.card := by
  let L := univ.filter fun x => col x=b
  let R := univ.filter fun x => col x≠b
  have bip : G.IsBipartiteWith L R := by
    constructor
    · exact Set.disjoint_left.mpr (by simp [L,R])
    · intro x y hxy; have hc := hp hxy
      simp only [L,R,mem_coe,mem_filter,mem_univ,true_and]
      cases b <;> cases ex : col x <;> cases ey : col y <;> simp_all
  rw [← isBipartiteWith_sum_degrees_eq_card_edges bip,
    card_eq_sum_card_fiberwise (show ((arc G col b:Set (V×V))).MapsTo Prod.fst L from fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩)]
  apply sum_congr rfl
  intro v hv
  have he : ((arc G col b).filter fun x => x.1=v) = {v} ×ˢ G.neighborFinset v := by
    ext ⟨x,y⟩; simp [arc]; grind
  simp [he]

private lemma high_arcs (G : SimpleGraph V) (A : Finset (V×V)) (ha : ∀ e∈A, G.Adj e.1 e.2) (s : ℕ) :
    A.card ≤ (A.filter fun e => s<G.degree e.1 ∧ s<G.degree e.2).card + 2*Fintype.card V*s := by
  let L := univ.filter fun v => G.degree v ≤ s
  have h1 := card_le_preimages A L Prod.fst (m := s) (by
    intro x hx
    have h : slice A Prod.fst x ⊆ {x} ×ˢ G.neighborFinset x := by
      rintro ⟨v,y⟩ hv; obtain ⟨hh,rfl⟩ := mem_slice.mp hv
      simpa using ha (v,y) hh
    exact (card_le_card h).trans (by simpa using (mem_filter.mp hx).2))
  have h2 := card_le_preimages A L Prod.snd (m := s) (by
    intro x hx
    have h : slice A Prod.snd x ⊆ G.neighborFinset x ×ˢ {x} := by
      rintro ⟨v,y⟩ hv; obtain ⟨hh,rfl⟩ := mem_slice.mp hv
      simpa using (ha (v,y) hh).symm
    exact (card_le_card h).trans (by simpa using (mem_filter.mp hx).2))
  let H := A.filter fun e => s<G.degree e.1 ∧ s<G.degree e.2
  have hs : A ⊆ H ∪ ((A.filter fun e => e.1∈L) ∪ (A.filter fun e => e.2∈L)) := by
    intro e he; simp [H,L,he]; omega
  have := (card_le_card hs).trans (card_union_le ..)
  have := card_union_le (A.filter fun e => e.1∈L) (A.filter fun e => e.2∈L)
  have := Nat.mul_le_mul_right s (card_le_univ L)
  change A.card ≤ H.card+_; rw [Nat.mul_assoc]; omega

private lemma raw_lower (G : SimpleGraph V) (col : V → Bool) (b : Bool) (s : ℕ) :
    ((arc G col b).filter fun e => s<G.degree e.1 ∧ s<G.degree e.2).card * s^2 ≤ (raw3 G col b).card := by
  let H := (arc G col b).filter fun e => s<G.degree e.1 ∧ s<G.degree e.2
  have hh (e : V×V) (he : e∈H) : s^2 ≤ (slice (raw3 G col b) Prod.fst e).card := by
    obtain ⟨ha,h1,h2⟩ := mem_filter.mp he
    let U := (G.neighborFinset e.1).erase e.2
    let W := (G.neighborFinset e.2).erase e.1
    have hU : s ≤ U.card := by have := pred_card_le_card_erase (s := G.neighborFinset e.1) (a := e.2); rw [card_neighborFinset_eq_degree] at this; dsimp [U]; omega
    have hW : s ≤ W.card := by have := pred_card_le_card_erase (s := G.neighborFinset e.2) (a := e.1); rw [card_neighborFinset_eq_degree] at this; dsimp [W]; omega
    have hs : slice (raw3 G col b) Prod.fst e = {e} ×ˢ (U ×ˢ W) := by
      ext ⟨v,zw⟩; simp [raw3,U,W]; grind
    rw [hs]; simpa [pow_two] using Nat.mul_le_mul hU hW
  calc _ = ∑ _i ∈ H, s^2 := by simp [H]
       _ ≤ ∑ i ∈ H, ((raw3 G col b).filter fun x => x.1=i).card := sum_le_sum (fun i hi => by
         convert! hh i hi using 1
         congr 1; ext; simp [slice])
       _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le ..

private theorem remove_bad3 {K : ℕ} (w : Host K) :
    (raw3 w.G w.col w.b).card ≤ (good3 w.G w.col w.b w.B).card + 2*(badTwo w.G w.B).card*(K*w.d) := by
  let S := raw3 w.G w.col w.b
  let bad := badTwo w.G w.B
  have ha := card_le_preimages S bad left3 (m := K*w.d) (by
    intro q _
    apply le_trans _ (w.deg q.2.2); rw [← card_neighborFinset_eq_degree]
    apply card_le_card_of_injOn (fun p => p.2.2)
    · rintro ⟨⟨x,m⟩,⟨z,y⟩⟩ h
      obtain ⟨hh,rfl⟩ := mem_slice.mp h
      simp only [S,raw3,mem_filter,mem_univ,true_and,mem_erase] at hh
      exact hh.2.2.2
    · rintro ⟨⟨x,m⟩,⟨z,y⟩⟩ hx ⟨⟨x',m'⟩,⟨z',y'⟩⟩ hx' h
      have := (mem_slice.mp hx).2.trans (mem_slice.mp hx').2.symm
      simp only [left3,Prod.mk.injEq] at this ⊢; tauto)
  have hb := card_le_preimages S bad right3 (m := K*w.d) (by
    intro q _
    apply le_trans _ (w.deg q.1); rw [← card_neighborFinset_eq_degree]
    apply card_le_card_of_injOn (fun p => p.2.1)
    · rintro ⟨⟨x,m⟩,⟨z,y⟩⟩ h
      obtain ⟨hh,rfl⟩ := mem_slice.mp h
      simp only [S,raw3,mem_filter,mem_univ,true_and,mem_erase] at hh
      exact hh.2.1.2
    · rintro ⟨⟨x,m⟩,⟨z,y⟩⟩ hx ⟨⟨x',m'⟩,⟨z',y'⟩⟩ hx' h
      have := (mem_slice.mp hx).2.trans (mem_slice.mp hx').2.symm
      simp only [right3,Prod.mk.injEq] at this ⊢; tauto)
  let L := S.filter (fun p => left3 p∈bad)
  let R := S.filter (fun p => right3 p∈bad)
  let H := good3 w.G w.col w.b w.B
  have h : S ⊆ H ∪ (L∪R) := by intro x hx; simp [H,L,R,S,good3,bad,show x∈raw3 w.G w.col w.b from hx]; tauto
  have := (card_le_card h).trans (card_union_le ..)
  have := card_union_le L R
  change S.card ≤ H.card + 2*bad.card*(K*w.d)
  have hla : L.card ≤ bad.card*(K*w.d) := by convert! ha using 1; congr 1; ext; simp [L]
  have hrb : R.card ≤ bad.card*(K*w.d) := by convert! hb using 1; congr 1; ext; simp [R]
  nlinarith only [this,‹S.card ≤ _›,hla,hrb]

/-- A positive fraction on the nd³ scale survives both specified two-path tests;
importantly the prefactor and initial allowance are independent of B. -/
theorem good3_many {β c : ℝ} (hb : 0≤β) (hc : 0<c) (K : ℕ) : ∃ A : ℕ, 0<A ∧
    ∀ᶠ w in regime β K, w.Dense c → w.n*w.d^3 ≤ A*(good3 w.G w.col w.b w.B).card := by
  obtain ⟨j,hj⟩ := exists_nat_gt (1/c)
  let L := j+1
  have hL : 0<L := Nat.succ_pos _
  have hLc : 1 ≤ (L:ℝ)*c := by have := (div_lt_iff₀ hc).mp hj; dsimp [L]; push_cast; linarith
  let A := (2*L)*(16*L)^2
  refine ⟨2*A,by dsimp [A]; positivity,?_⟩
  filter_upwards [eventually_degree hb K (fun _ => 8*L),eventually_error_nat β K (4*A*K)] with w hd hbad
  intro hed
  let s := w.d/(8*L)
  have hs : 1 ≤ s := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hd)
  have hsd : s*(8*L) ≤ w.d := Nat.div_mul_le_self ..
  have hds : w.d ≤ 16*L*s := by
    have h : w.d < (s+1)*(8*L) := by simpa [s,mul_comm] using Nat.lt_mul_div_succ w.d (show 0 < 8*L by positivity)
    nlinarith only [h,Nat.mul_le_mul_left (8*L) hs]
  let E := arc w.G w.col w.b
  let H := E.filter fun e => s<w.G.degree e.1 ∧ s<w.G.degree e.2
  have hde : w.n*w.d ≤ L*E.card := by
    dsimp [E]; rw [arc_eq w.G w.col w.b w.proper]; unfold Host.Dense at hed
    have h₁ := mul_le_mul_of_nonneg_left hed (Nat.cast_nonneg L)
    have h₂ := mul_le_mul_of_nonneg_right hLc (show 0≤(w.n:ℝ)*w.d by positivity)
    exact_mod_cast (show (w.n:ℝ)*w.d ≤ L*w.G.edgeFinset.card by nlinarith only [h₁,h₂])
  have hh := high_arcs w.G E (fun _ he => (mem_filter.mp he).2.2) s
  change E.card ≤ H.card + 2*Fintype.card (Fin w.n)*s at hh
  rw [Fintype.card_fin] at hh
  have hhh : w.n*w.d ≤ (2*L)*H.card := by
    have h₁ := Nat.mul_le_mul_left L hh; have h₂ := Nat.mul_le_mul_left w.n hsd
    nlinarith only [hde,h₁,h₂]
  have hraw := raw_lower w.G w.col w.b s
  change H.card*s^2 ≤ _ at hraw
  have hr : w.n*w.d^3 ≤ A*(raw3 w.G w.col w.b).card := calc
    _ = (w.n*w.d)*w.d^2 := by ring
    _ ≤ (2*L)*H.card*(16*L*s)^2 := Nat.mul_le_mul hhh (Nat.pow_le_pow_left hds 2)
    _ = A*(H.card*s^2) := by dsimp [A]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hraw
  have hh₁ := Nat.mul_le_mul_left (2*A) (remove_bad3 w)
  have hh₂ := Nat.mul_le_mul_right w.d hbad
  nlinarith only [hh₁,hh₂,hr]

end
end PP.PL
