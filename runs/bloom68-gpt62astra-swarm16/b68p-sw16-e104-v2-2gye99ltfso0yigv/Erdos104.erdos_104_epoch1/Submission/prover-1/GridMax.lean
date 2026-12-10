import Mathlib

/-! Discrete maximal estimate for square windows of a finite rank grid, and local
linear site cap from uniformly Lipschitz bounded odometers. No stationarity or
path parametrization at unbounded nonstandard time is used. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos104.GridMax
abbrev Grid := ℕ × ℕ

def sep (p q : Grid) := max (Nat.dist p.1 q.1) (Nat.dist p.2 q.2)
@[simp] lemma sep_self (p : Grid) : sep p p = 0 := by simp [sep]
lemma sep_comm (p q : Grid) : sep p q = sep q p := by simp only [sep,Nat.dist_comm]
lemma triangle (p q t : Grid) : sep p t ≤ sep p q + sep q t := by
  unfold sep; apply max_le
  · exact (Nat.dist.triangle_inequality ..).trans (Nat.add_le_add (le_max_left ..) (le_max_left ..))
  · exact (Nat.dist.triangle_inequality ..).trans (Nat.add_le_add (le_max_right ..) (le_max_right ..))

def box (p : Grid) (r : ℕ) : Finset Grid :=
  Icc (p.1-r) (p.1+r) ×ˢ Icc (p.2-r) (p.2+r)
@[simp] lemma mem_box {p q : Grid} {r : ℕ} : q ∈ box p r ↔ sep p q ≤ r := by
  simp only [box,mem_product,mem_Icc,sep,max_le_iff,Nat.dist]; omega
lemma card_box (p : Grid) (r : ℕ) : (box p r).card ≤ (2*r+1)^2 := by
  simp only [box,card_product,Nat.card_Icc,sq]
  apply Nat.mul_le_mul <;> omega

/-- Marked source samples in a box (allow any multiplicity across samples). -/
def read {W : Type*} (S : Finset W) (loc : W → Grid) (p : Grid) (r : ℕ) :=
  S.filter fun s => loc s ∈ box p r

/-- Finite weak-(1,1) estimate with explicit area factor. Test scales and multiplicities
are arbitrary. At each step discard centers in a doubled maximal witness box, and
remove the tested samples in the undoubled one. -/
theorem weak {W : Type*} (X : Finset Grid) (S : Finset W) (loc : W → Grid) (rad : Grid → ℕ)
    {k : ℝ} (hk : 0 ≤ k) (hr : ∀ p ∈ X, 0 < rad p)
    (heavy : ∀ p ∈ X, k*(rad p:ℝ)^2 ≤ ((read S loc p (rad p)).card:ℝ)) :
    k*X.card ≤ 25*S.card := by
  classical
  induction X using Finset.strongInductionOn generalizing S
  rename_i X ih
  rcases X.eq_empty_or_nonempty with rfl|hX
  · simp
  obtain ⟨p,hp,hmax⟩ := exists_max_image X rad hX
  let Y := X \ box p (2*rad p)
  have hY : Y ⊂ X :=
    ssubset_iff_of_subset (sdiff_subset (s:=X) (t:=box p (2*rad p))) |>.mpr
      ⟨p,hp,fun h => (mem_sdiff.mp h).2 (mem_box.mpr (by simp))⟩
  let T := read S loc p (rad p)
  have hread : ∀ q ∈ Y, read (S\T) loc q (rad q) = read S loc q (rad q) := by
    intro q hq
    obtain ⟨hqin,hqout⟩ := mem_sdiff.mp hq
    ext w
    simp only [read,mem_filter,mem_sdiff,T,and_assoc]
    refine ⟨fun h => ⟨h.1,h.2.2⟩,fun ⟨hs,hw⟩ => ⟨hs,fun ht => ?_,hw⟩⟩
    apply hqout; apply mem_box.mpr
    have hwq := mem_box.mp hw
    have hwp := mem_box.mp ht.2
    have hd := triangle p (loc w) q
    rw [sep_comm (loc w) q] at hd
    have := hmax q hqin; omega
  have hy := ih Y hY (S\T) (fun q hq => hr q (mem_sdiff.mp hq).1) (fun q hq =>
    by rw [hread q hq]; exact heavy q (mem_sdiff.mp hq).1)
  have hsT : T ⊆ S := filter_subset ..
  have rs := card_sdiff_add_card_eq_card hsT
  have rx := card_sdiff_add_card_inter X (box p (2*rad p))
  change Y.card + _ = X.card at rx
  have hcount : (X ∩ box p (2*rad p)).card ≤ 25*(rad p)^2 := by
    apply (card_le_card inter_subset_right).trans (le_trans (card_box ..) ?_)
    have hpos := hr p hp
    have he : 2 * (2 * rad p)+1 ≤ 5 * rad p := by omega
    exact (Nat.pow_le_pow_left he 2).trans_eq (by ring)
  have hleft : k*((X ∩ box p (2*rad p)).card:ℝ) ≤ 25*T.card := calc
    _ ≤ k*(25*(rad p:ℝ)^2) := mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) hk
    _ = 25*(k*(rad p:ℝ)^2) := by ring
    _ ≤ _ := by gcongr; exact heavy p hp
  rw [←rx,←rs,Nat.cast_add,Nat.cast_add]; linarith

/-- One grid site path per original label (input charts may supply nonphysical
interpolating samples). Times of genuine entries lie in `[0,L]`; evaluating the
path one more `n` steps is always allowed, eliminating endpoint losses. -/
def samples {V : Type*} (A : Finset V) (L n : ℕ) := A ×ˢ range (L+n+1)

def touches {V : Type*} (A : Finset V) (path : V → ℕ → Grid) (L : ℕ) (p : Grid) (r : ℕ) :=
  A.filter fun v => ∃ t ≤ L, path v t ∈ box p r

theorem touch_bill {V : Type*} (A : Finset V) (path : V → ℕ → Grid) (L n r : ℕ) (hr : r ≤ n)
    (lip : ∀ v ∈ A, ∀ t u, sep (path v t) (path v u) ≤ Nat.dist t u) (p : Grid) :
    (touches A path L p r).card*r ≤
      (read (samples A L n) (fun s => path s.1 s.2) p (2*r)).card := by
  classical
  let hit := touches A path L p r
  choose T ht hpos using fun v : {v // v ∈ hit} => (mem_filter.mp v.property).2
  let time (v : V) := if h : v ∈ hit then T ⟨v,h⟩ else 0
  let enc (a : V×ℕ) := (a.1,time a.1 + a.2)
  suffices hc : (hit ×ˢ range r).card ≤ _ by simpa only [hit, card_product,card_range] using hc
  apply card_le_card_of_injOn enc
  · intro a ha
    obtain ⟨hv,hr'⟩ := mem_product.mp ha
    have ht' : time a.1 = T ⟨_,hv⟩ := dif_pos hv
    have hT := ht ⟨_,hv⟩
    have hlt := mem_range.mp hr'
    have hin : a.1 ∈ A := (mem_filter.mp hv).1
    change enc a ∈ read _ _ _ _
    apply mem_filter.mpr; refine ⟨mem_product.mpr ⟨hin,mem_range.mpr ?_⟩,mem_box.mpr ?_⟩
    · dsimp only [enc]; omega
    · dsimp only [enc]; have hdist := triangle p (path a.1 (time a.1)) (path a.1 (time a.1+a.2))
      have hpath := lip a.1 hin (time a.1) (time a.1+a.2)
      have hinit := mem_box.mp (hpos ⟨_,hv⟩)
      change sep p (path a.1 (T ⟨_,hv⟩)) ≤ r at hinit
      rw [←ht'] at hinit
      unfold Nat.dist at hpath; omega
  · rintro ⟨v,t⟩ _ ⟨v',t'⟩ _ he
    have hv : v=v' := congrArg Prod.fst he; subst v'
    have ht : time v+t = time v+t' := congrArg Prod.snd he
    simp only [Prod.mk.injEq,true_and]; omega

/-- Simultaneous local label cap at every scale up to `n`, off few grid roots. -/
theorem bad_touch {V : Type*} (A : Finset V) (path : V → ℕ → Grid) (L n : ℕ)
    (lip : ∀ v ∈ A, ∀ t u, sep (path v t) (path v u) ≤ Nat.dist t u)
    (X : Finset Grid) {k : ℝ} (hk : 0 ≤ k)
    (hX : ∀ p ∈ X, ∃ r, 0 < r ∧ r ≤ n ∧ k*(r:ℝ) ≤ (touches A path L p r).card) :
    k*X.card ≤ 100*(A.card*((L+n+1):ℕ):ℕ) := by
  choose R hpos hr hbad using fun p : {p // p ∈ X} => hX p p.property
  let rad (p : Grid) := if hp : p ∈ X then 2*R ⟨p,hp⟩ else 1
  let S := samples A L n
  let f (q : V×ℕ) := path q.1 q.2
  have hb : ∀ p ∈ X, (k/4)*(rad p:ℝ)^2 ≤ ((read S f p (rad p)).card:ℝ) := by
    intro p hp
    rw [show rad p = 2*R ⟨p,hp⟩ from dif_pos hp]
    have hb := hbad ⟨p,hp⟩
    have h₁ := touch_bill A path L n (R ⟨p,hp⟩) (hr ⟨p,hp⟩) lip p
    push_cast
    calc _ = (k*(R ⟨p,hp⟩:ℝ))*R ⟨p,hp⟩ := by ring
         _ ≤ _ := (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)).trans (by exact_mod_cast h₁)
  have h := weak X S f rad (by positivity : 0≤k/4) (fun p hp => by
    rw [show rad p=2*R ⟨p,hp⟩ from dif_pos hp]; exact Nat.mul_pos (by decide) (hpos _)) hb
  simp only [S,samples,card_product,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h ⊢
  linarith

end Erdos104.GridMax
