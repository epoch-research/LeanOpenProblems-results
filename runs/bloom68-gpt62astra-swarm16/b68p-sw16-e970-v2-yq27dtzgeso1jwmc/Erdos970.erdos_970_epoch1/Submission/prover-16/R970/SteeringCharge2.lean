import Submission.R970.Steering2

/-! # Bounded-overlap transport from distinct macro prefixes to preterminal products -/
namespace Erdos970.Steer2
open Finset Real
noncomputable section

/-- Flatten the chronological prime pairs. -/
def flat : List Pair → List ℕ
  | [] => []
  | (p,q)::w => p :: q :: flat w

@[simp] lemma flat_prod (w : List Pair) : (flat w).prod = val w := by
  induction w with
  | nil => rfl
  | cons h w ih => rcases h with ⟨p,q⟩; simp [flat,val,ih,mul_assoc]

@[simp] lemma flat_length (w : List Pair) : (flat w).length=2*w.length := by
  induction w with
  | nil => simp [flat]
  | cons h w ih => rcases h with ⟨p,q⟩; simp [flat,ih,Nat.mul_add,Nat.add_assoc]

lemma flat_injective : Function.Injective flat := by
  intro a
  induction a with
  | nil =>
    intro b h
    cases b with
    | nil => rfl
    | cons x b => rcases x with ⟨p,q⟩; simp [flat] at h
  | cons h v ih =>
    rcases h with ⟨p,q⟩
    intro b he
    cases b with
    | nil => simp [flat] at he
    | cons x w =>
      rcases x with ⟨a,b⟩
      simp only [flat,List.cons.injEq] at he
      obtain ⟨rfl,rfl,hh⟩ := he
      rw [ih hh]


lemma admits_members {w : List Pair} {y t : ℝ} (h : Admits y t w) :
    (∀ p ∈ flat w, p.Prime ∧ t < log p) ∧ (flat w).Pairwise (· < ·) := by
  induction w generalizing y t with
  | nil => simp [flat]
  | cons a w ih =>
    rcases a with ⟨p,q⟩
    obtain ⟨hp,hq,ht,hpq,_,hw⟩ := h
    obtain ⟨ha,hs⟩ := ih hw
    have natlt {a b : ℕ} (h₁ : a.Prime) (h₂ : b.Prime) (hab : log a < log b) : a < b := by
      have h₁' : 0 < (a:ℝ) := by exact_mod_cast h₁.pos
      have h₂' : 0 < (b:ℝ) := by exact_mod_cast h₂.pos
      exact_mod_cast (log_lt_log_iff h₁' h₂').mp hab
    simp only [flat,List.mem_cons,List.pairwise_cons]
    refine ⟨?_,?_,?_,hs⟩
    · intro r h; rcases h with rfl|rfl|h
      · exact ⟨hp,ht⟩
      · exact ⟨hq,ht.trans hpq⟩
      · exact ⟨(ha r h).1,(ht.trans hpq).trans (ha r h).2⟩
    · intro r h; rcases h with rfl|h
      · exact natlt hp hq hpq
      · exact natlt hp (ha r h).1 (hpq.trans (ha r h).2)
    · intro r h
      exact natlt hq (ha r h).1 (ha r h).2

/-- Recovery including the origin product; in particular no coprimality is assumed by the
caller, it follows from the sorted steps. -/
lemma recover {u : ℕ} (hu : u≠0) {y t : ℝ} (ht : ∀ p ∈ u.primeFactorsList, log p ≤ t)
    {w : List Pair} (hw : Admits y t w) :
    u.primeFactorsList ++ flat w = (u*val w).primeFactorsList := by
  have h := admits_members hw
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) _ (Nat.primeFactorsList_sorted _).pairwise
  · exact Nat.primeFactorsList_unique (by simp [Nat.prod_primeFactorsList hu]) (by
      intro p hp; rcases List.mem_append.mp hp with h₁|h₁
      · exact Nat.prime_of_mem_primeFactorsList h₁
      · exact (h.1 p h₁).1)
  · apply List.pairwise_append.mpr
    refine ⟨(Nat.primeFactorsList_sorted _).pairwise,h.2.imp (fun hab => le_of_lt hab),?_⟩
    intro a ha b hb
    have h₁ : 0 < (a:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactorsList ha).pos
    have h₂ : 0 < (b:ℝ) := by exact_mod_cast (h.1 b hb).1.pos
    exact_mod_cast (log_le_log_iff h₁ h₂).mp ((ht a ha).trans (h.1 b hb).2.le)

abbrev Tag := ℕ × List Pair

def total (b : Tag) : ℕ := b.1*val b.2

def rows (s : Finset ℕ) (R : ℕ → Finset (List Pair)) : Finset Tag :=
  s.biUnion fun p => (R p).map ⟨fun w => (p,w), fun _ _ h => (Prod.mk.inj h).2⟩

lemma mem_rows {s R p w} : (p,w) ∈ rows s R ↔ p ∈ s ∧ w ∈ R p := by
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,hh⟩ := by simpa only [rows,mem_biUnion,mem_map] using h
    change (a,b) = (p,w) at hh
    cases hh; exact ⟨ha,hb⟩
  · rintro ⟨hp,hw⟩
    exact mem_biUnion.mpr ⟨p,hp,mem_map.mpr ⟨w,hw,rfl⟩⟩

lemma rows_sum {s R} (f : Tag → ℝ) :
    ∑ b ∈ rows s R, f b = ∑ p ∈ s, ∑ w ∈ R p, f (p,w) := by
  rw [rows,sum_biUnion]
  · simp only [sum_map]; rfl
  · intro a _ b _ hab
    apply disjoint_left.mpr
    intro v h h'
    obtain ⟨u,_,rfl⟩ := mem_map.mp h
    obtain ⟨w,_,h⟩ := mem_map.mp h'
    exact hab ((Prod.mk.inj h).1.symm)

lemma fiber_le_four {s : Finset ℕ} {R : ℕ → Finset (List Pair)}
    (h0 : ∀ p ∈ s, p≠0)
    (hrec : ∀ u ∈ s, ∀ w ∈ R u,
      u.primeFactorsList ++ flat w = (u*val w).primeFactorsList)
    (hlen : ∀ u ∈ s, ∀ w ∈ R u, 2 ≤ w.length ∧ w.length ≤ 5) (v : ℕ) :
    ((rows s R).filter (fun b => total b = v)).card ≤ 4 := by
  let B := (rows s R).filter (fun b => total b = v)
  have pick (b : Tag) (hb : b ∈ B) : b.1∈s ∧ b.2∈R b.1 ∧
      b.1.primeFactorsList ++ flat b.2 = v.primeFactorsList := by
    obtain ⟨hm,hv⟩ := mem_filter.mp hb
    have ⟨hs,hr⟩ := mem_rows.mp hm
    exact ⟨hs,hr,by rw [hrec _ hs _ hr]; change (total b).primeFactorsList=v.primeFactorsList; rw [hv]⟩
  have hcard := card_le_card_of_injOn (s := B) (t := Finset.Icc 2 5) (fun b:Tag => b.2.length)
    (fun b hb => mem_Icc.mpr (hlen _ (pick b hb).1 _ (pick b hb).2.1)) (by
      intro a ha b hb he
      obtain ⟨hs,_,hh⟩ := pick a ha
      obtain ⟨hs',_,hh'⟩ := pick b hb
      have eqf := hh.trans hh'.symm
      change a.2.length=b.2.length at he
      have len := congrArg List.length eqf
      simp only [List.length_append,flat_length] at len
      have lens : a.1.primeFactorsList.length=b.1.primeFactorsList.length := by omega
      have eqs := List.append_inj_left eqf lens
      have ep := congrArg List.prod eqs
      simp only [Nat.prod_primeFactorsList (h0 _ hs), Nat.prod_primeFactorsList (h0 _ hs')] at ep
      have eqw := flat_injective (List.append_cancel_left (eqs ▸ eqf))
      exact Prod.ext ep eqw)
  exact hcard.trans (by decide : (Finset.Icc 2 5).card ≤ 4)

lemma charge {s : Finset ℕ} {R : ℕ → Finset (List Pair)} {c : ℝ}
    (h0 : ∀ p ∈ s, p≠0)
    (hrec : ∀ u ∈ s, ∀ w ∈ R u, u.primeFactorsList ++ flat w = (u*val w).primeFactorsList)
    (hlen : ∀ u ∈ s, ∀ w ∈ R u, 2 ≤ w.length ∧ w.length ≤ 5)
    (hm : ∀ u ∈ s, c ≤ ∑ w ∈ R u, (val w:ℝ)⁻¹) :
    c*(∑ p∈s, (p:ℝ)⁻¹) ≤ 4*(∑ v ∈ (rows s R).image total, (v:ℝ)⁻¹) := by
  let B := rows s R
  let D := B.image total
  have htag : c*(∑ p∈s, (p:ℝ)⁻¹) ≤ ∑ b∈B, (total b:ℝ)⁻¹ := by
    rw [rows_sum,mul_sum]
    apply sum_le_sum
    intro p hp
    calc
      _ ≤ (∑ w ∈ R p, (val w:ℝ)⁻¹)*(p:ℝ)⁻¹ := by gcongr; exact hm p hp
      _ = _ := by simp [total,Nat.cast_mul,sum_mul]
  have fiber_identity := sum_fiberwise_of_maps_to (s := B) (t := D) (g := total)
    (fun k hk => mem_image_of_mem total hk) (fun b => (total b:ℝ)⁻¹)
  rw [← fiber_identity] at htag
  apply htag.trans
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  calc
    (∑ b ∈ B with total b=v, (total b:ℝ)⁻¹) = ∑ _b ∈ B with total _b=v, (v:ℝ)⁻¹ := by
      apply sum_congr rfl
      intro b hb; rw [(mem_filter.mp hb).2]
    _ = (((B.filter (fun b => total b = v)).card : ℕ):ℝ) * (v:ℝ)⁻¹ := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast fiber_le_four h0 hrec hlen v

/-- End-to-end steering on an arbitrary set of distinct true prefix products.  Gives a *set*
of distinct extended moduli, rather than a sum with potentially repeated charges. -/
theorem physical_products : ∃ L0 : ℝ, 0 < L0 ∧ ∀ {L : ℝ}, L0 ≤ L →
    ∀ (s : Finset ℕ) (y t : ℕ → ℝ),
      (∀ p∈s, p≠0 ∧ (∀ a ∈ p.primeFactorsList, log a ≤ t p) ∧
        L/100 ≤ y p ∧ y p ≤ L/10 ∧ 3*t p ≤ y p) →
      ∃ U : Finset ℕ, (1/10000:ℝ)^10 * (∑ p∈s, (p:ℝ)⁻¹) ≤ 4*(∑ v∈U, (v:ℝ)⁻¹) ∧
      ∀ v ∈ U, ∃ p ∈ s, ∃ w : List Pair,
        v=p*val w ∧ p.primeFactorsList ++ flat w = v.primeFactorsList ∧
        2 ≤ w.length ∧ w.length ≤ 5 ∧ Admits (y p) (t p) w ∧
        0.6*L ≤ height (y p) w ∧ height (y p) w ≤ 0.61*L ∧
        3*last (t p) w ≤ height (y p) w := by
  classical
  obtain ⟨L0,hL0,hst⟩ := steering
  refine ⟨L0,hL0,?_⟩
  intro L hL s y t hs
  have hsel (p : s) := hst hL (hs p p.2).2.2.1 (hs p p.2).2.2.2.1 (hs p p.2).2.2.2.2
  choose j jlo jhi r _ _ _ hmass hwork using hsel
  let R := fun p => if h:p∈s then rect (j ⟨p,h⟩) (y p) (r ⟨p,h⟩) else ∅
  have hwr (p) (h:p∈s) (w) (hw:w∈R p) := hwork ⟨p,h⟩ w (by simpa [R,h] using hw)
  have hlen (p) (h:p∈s) (w) (hw:w∈R p) : 2 ≤ w.length ∧ w.length ≤ 5 := by
    rw [(hwr _ h _ hw).1]; exact ⟨jlo _,jhi _⟩
  have hrec (p) (h:p∈s) (w) (hw:w∈R p) := recover (hs _ h).1 (hs _ h).2.1 (hwr _ h _ hw).2.1
  refine ⟨(rows s R).image total,charge (fun p h => (hs p h).1) hrec hlen ?_,?_⟩
  · intro p h
    simpa [R,h] using hmass ⟨p,h⟩
  · intro v hv
    obtain ⟨⟨p,w⟩,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨hp,hw⟩ := mem_rows.mp hu
    exact ⟨p,hp,w,rfl,hrec _ hp _ hw,(hlen _ hp _ hw).1,(hlen _ hp _ hw).2,(hwr _ hp _ hw).2⟩

end
end Erdos970.Steer2
