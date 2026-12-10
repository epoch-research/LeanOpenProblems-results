import Submission.LineBezout
import Submission.GridIncidence

/-! # Composition grid traces of the chord correspondence -/
noncomputable section
open Finset
namespace Erdos104.LineQuartic
abbrev Pt := ℝ × ℝ

def hit (p : Pt) (x z : ℝ) : Prop :=
  ((x-p.1)^2+p.2^2)*((z-p.1)^2+p.2^2)=4*p.2^2

instance (p : Pt) (x z : ℝ) : Decidable (hit p x z) := Classical.propDecidable _

lemma hit_symm (p : Pt) (x z : ℝ) : hit p x z ↔ hit p z x := by unfold hit; rw [mul_comm]

def row (A : Finset ℝ) (p : Pt) (x : ℝ) := A.filter (hit p x)

lemma row_le_two (A : Finset ℝ) {p : Pt} (hp : 0<p.2) (x : ℝ) : (row A p x).card≤2 := by
  classical
  have h : (row A p x).card ≤ (univ : Finset Bool).card := by
    apply card_le_card_of_injOn (fun z : ℝ => decide (p.1≤z))
    · intro _ _; exact mem_univ _
    intro a ha b hb he
    have ha := (mem_filter.mp ha).2; have hb := (mem_filter.mp hb).2
    have hn : (x-p.1)^2+p.2^2 ≠ 0 := by positivity
    have hs : (a-p.1)^2+p.2^2 = (b-p.1)^2+p.2^2 := mul_left_cancel₀ hn (ha.trans hb.symm)
    replace hs := add_right_cancel hs
    by_cases hle : p.1 ≤ a
    · have hb' : p.1 ≤ b := by simpa [hle] using he
      nlinarith
    · have hb' : ¬ p.1 ≤ b := by simpa [hle] using he
      nlinarith
  simpa using h

/-- Each exact ordered branch is a monotone or antitone relation. -/
abbrev Key := Bool × Bool × Bool × Bool

def orient (b : Bool) (x y : ℝ) : Prop := if b then x≤y else y≤x

def sign (c x : ℝ) := decide (c≤x)

private lemma cmpSq {b : Bool} {c x y : ℝ} (h : sign c x = b) (h' : sign c y = b) :
    orient b x y ↔ (x-c)^2≤(y-c)^2 := by
  cases b
  · simp [sign] at h h'; simp only [orient,Bool.false_eq_true,if_false]; constructor <;> intro he <;> nlinarith
  · simp [sign] at h h'; simp only [orient,if_true]; constructor <;> intro he <;> nlinarith

private lemma hit_order {p : Pt} {x z X Z : ℝ} (hp : 0<p.2) (h : hit p x z) (H : hit p X Z)
    {b c : Bool} (hx : sign p.1 x=b) (hX : sign p.1 X=b) (hz : sign p.1 z=c) (hZ : sign p.1 Z=c) :
    orient b x X ↔ orient c Z z := by
  rw [cmpSq hx hX,cmpSq hZ hz]
  have HH : ((x-p.1)^2+p.2^2)*((z-p.1)^2+p.2^2)=((X-p.1)^2+p.2^2)*((Z-p.1)^2+p.2^2) := h.trans H.symm
  have ypos (x : ℝ) : 0 < (x-p.1)^2+p.2^2 := by positivity
  constructor
  · intro he; by_contra! hbad
    apply HH.not_lt
    calc
      _ ≤ ((X-p.1)^2+p.2^2)*((z-p.1)^2+p.2^2) := mul_le_mul_of_nonneg_right (by linarith) (ypos _).le
      _ < _ := mul_lt_mul_of_pos_left (by linarith) (ypos _)
  · intro he; by_contra! hbad
    apply HH.symm.not_lt
    calc
      _ ≤ ((X-p.1)^2+p.2^2)*((z-p.1)^2+p.2^2) := mul_le_mul_of_nonneg_left (by linarith) (ypos _).le
      _ < _ := mul_lt_mul_of_pos_right (by linarith) (ypos _)

def dir (k : Key) : Bool := ((k.1 == k.2.1) == (k.2.2.1 == k.2.2.2))

def key (p q : Pt) (x z y : ℝ) : Key := (sign p.1 x,sign p.1 z,sign q.1 z,sign q.1 y)

def trace (A : Finset ℝ) (p q : Pt) (k : Key) : Finset Pt := by classical
  exact (A×ˢA).filter fun v => ∃z∈A, hit p v.1 z ∧ hit q v.2 z ∧ key p q v.1 z v.2=k

lemma mem_trace {A : Finset ℝ} {p q v : Pt} {k : Key} :
    v ∈ trace A p q k ↔ v∈A×ˢA ∧ ∃z∈A, hit p v.1 z ∧ hit q v.2 z ∧ key p q v.1 z v.2=k := by
  classical
  exact mem_filter

lemma trace_mono {A : Finset ℝ} {p q : Pt} (hp : 0<p.2) (hq : 0<q.2) (k : Key) {x y : Pt}
    (hx : x ∈ trace A p q k) (hy : y ∈ trace A p q k) : x.1≤y.1 ↔ orient (dir k) x.2 y.2 := by
  rcases (mem_trace.mp hx).2 with ⟨z,_,h1,h2,hk⟩
  rcases (mem_trace.mp hy).2 with ⟨Z,_,H1,H2,hK⟩
  rcases k with ⟨a,b,c,d⟩
  simp only [key,Prod.mk.injEq] at hk hK
  obtain ⟨hax,hbz,hcz,hdx⟩ := hk; obtain ⟨hay,hbZ,hcZ,hdy⟩ := hK
  have hL := hit_order hp h1 H1 hax hay hbz hbZ
  have hL' := hit_order hp H1 h1 hay hax hbZ hbz
  have hR := hit_order hq h2 H2 hdx hdy hcz hcZ
  have hR' := hit_order hq H2 h2 hdy hdx hcZ hcz
  cases a <;> cases b <;> cases c <;> cases d <;> simp [dir,orient] at * <;> tauto

lemma trace_graph {A : Finset ℝ} {p q : Pt} (hp : 0<p.2) (hq : 0<q.2) (k : Key) :
    Set.InjOn Prod.fst (trace A p q k : Set Pt) := by
  intro x hx y hy he
  have hxy := (trace_mono hp hq k hx hy).mp he.le
  have hyx := (trace_mono hp hq k hy hx).mp he.ge
  apply Prod.ext he
  cases d : dir k <;> simp [orient,d] at hxy hyx <;> linarith

end Erdos104.LineQuartic
