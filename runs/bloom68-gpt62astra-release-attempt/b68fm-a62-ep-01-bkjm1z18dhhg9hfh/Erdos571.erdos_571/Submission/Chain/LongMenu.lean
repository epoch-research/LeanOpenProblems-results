import Submission.Chain.LongRoute

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Dense ordered menu arcs. A shifted arc records slots 1 and 2; several
rows on that arc may have the same suffix, but at most `D` do. -/
namespace SC.Long
open Finset TreeCount Filter
open scoped Classical
noncomputable section

def directed (b : Bool) (x p : ℕ) := if b then (p,x) else (x,p)
theorem directed_inj {b x y p q} (eq : directed b x p = directed b y q) : x=y ∧ p=q := by
  cases b <;> simpa [directed,and_comm] using eq

theorem stored {H : Host} {x p b} (he : H.Adj x p) (hs : H.side x=b) : directed b x p∈H.edges := by
  rcases he with he|he <;> obtain ⟨_,_,ha,hb⟩ := H.valid _ he <;> dsimp only at ha hb <;> simp_all [directed]

def arc (s : ℕ) (o : Bool) (f : Lab) := directed (phase s o) (f s) (f (s+1))

theorem arc_mem {H s j o f} (hs : s<j) (hf : f∈paths H j o) : arc s o f ∈ H.edges :=
  stored ((Line.of_row hf).edge _ hs) ((row_fits hf).2.1 _ (mem_path_verts.mpr hs.le)).2

theorem restrictEdges (H : Host) (E : Finset (ℕ×ℕ)) (hE : E ⊆ H.edges) : ∃ J : Host,
    J.Sub H ∧ J.edges=E := ⟨⟨H.verts,E,H.side,fun e he ↦ H.valid e (hE he)⟩,⟨rfl,rfl,hE⟩,rfl⟩

theorem edge_upper {H : Host} {D} (hD : ∀ z, (H.nb z).card≤D) : H.edges.card ≤ H.verts.card*D := by
  refine fiber_upper _ Prod.fst H.verts (fun e he ↦ (H.valid e he).1) (fun x _ ↦ (card_le_card_of_injOn Prod.snd ?_ ?_).trans (hD x))
  · intro e he; obtain ⟨he,eq⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(H.valid _ he).2.1,eq ▸ Or.inl he⟩
  · intro e he a ha eq; exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp ha).2.symm) eq

/-- Retain a genuine subhost. Every edge of it, not merely the average edge,
 has the stated number of paths; arcs are taken in *host storage order*. -/
theorem dense_arcs {H j o s} (hs : s<j) {K n d C} (hd : 0<d) (hv : H.verts.card≤n)
    (hb : ∀ z, (H.nb z).card≤K*d) {T : Finset Lab} (ht : T ⊆ paths H j o)
    (mass : n*d^j ≤ C*T.card) : let c := 2*(K+1)*C
    ∃ J : Host, J.Sub H ∧ n*d ≤ c*K^(j-1)*J.edges.card ∧
      ∀ e∈J.edges, d^(j-1) ≤ c*(fiber T (arc s o) e).card := by
  intro c
  let cnt (e : ℕ×ℕ) := (fiber T (arc s o) e).card
  let E := H.edges.filter fun e ↦ d^(j-1) ≤ c*cnt e
  obtain ⟨J,hJ,rfl'⟩ := restrictEdges H E (filter_subset ..)
  refine ⟨J,hJ,?_,?_⟩
  case refine_2 => rw [rfl']; exact fun _ he ↦ (mem_filter.mp he).2
  rw [rfl']
  have hcnt (e) : cnt e ≤ (K*d)^(j-1) := by
    by_cases he : (fiber T (arc s o) e).Nonempty
    · obtain ⟨f,hf⟩ := he; apply two_count hs.le (show s+1≤j by omega) (by omega) hb ((filter_subset ..).trans ht)
      exact fun g hg ↦ directed_inj ((mem_filter.mp hg).2.trans (mem_filter.mp hf).2.symm)
    · simp [cnt,Finset.not_nonempty_iff_eq_empty.mp he]
  have sum : c*T.card ≤ E.card*(c*(K*d)^(j-1)) + H.edges.card*d^(j-1) := by
    rw [card_eq_sum_card_fiberwise (s:=T) (f:=arc s o) (t:=H.edges) (fun f hf ↦ arc_mem hs (ht hf)),mul_sum]
    calc _ ≤ ∑ e ∈ H.edges, ((if d^(j-1) ≤ c*cnt e then c*(K*d)^(j-1) else 0) + d^(j-1)) := by
           apply sum_le_sum; intro e _; split_ifs with h
           · exact (Nat.mul_le_mul_left c (hcnt e)).trans (Nat.le_add_right ..)
           · exact (show c*cnt e≤d^(j-1) by omega).trans (by simp)
         _ = _ := by simp [sum_add_distrib,← sum_filter,E]
  have he := Nat.mul_le_mul_right (d^(j-1)) ((edge_upper hb).trans (Nat.mul_le_mul_right _ hv))
  have hj : j-1+1=j := by omega
  rw [show j=j-1+1 from hj.symm,pow_succ] at mass
  have hm := Nat.mul_le_mul_left (2*(K+1)) mass
  rw [mul_pow] at sum
  apply Nat.le_of_mul_le_mul_right (c:=d^(j-1)) _ (pow_pos hd _)
  dsimp only [c] at *
  nlinarith only [hm,sum,he,Nat.zero_le (n*K*d*d^(j-1)),Nat.zero_le (n*d*d^(j-1))]

/-- All suffixes at a fixed pin live in one pool independent of the socket. -/
def pool (H : Host) (a : ℕ) (o : Bool) (p : ℕ) := fiber (paths H a o) (fun f ↦ f 0) p

theorem pool_bound {H a o p D} (hD : ∀ x, (H.nb x).card≤D) : (pool H a o p).card ≤ D^a := by
  simpa only [pool,fiber,path_edges_card] using tree_support_bound (o:=o) (path_tree a) hD (x:=0) (by simp) p

theorem pool_bad {H a o p D u} (hu : 0<u ∧ u≤a) (hD : ∀ x, (H.nb x).card≤D)
    (Q : Finset ℕ) : ((pool H a o p).filter fun g ↦ g u ∈ Q).card ≤ Q.card*D^(a-1) := by
  apply fiber_upper ((pool H a o p).filter fun g ↦ g u∈Q) (fun g ↦ g u) Q (fun _ hg ↦ (mem_filter.mp hg).2)
  intro x _; apply two_count (a:=0) (b:=u) (Nat.zero_le _) hu.2 (by omega) hD
    ((filter_subset ..).trans ((filter_subset ..).trans (filter_subset ..)))
  intro g hg; exact ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hg).1).1).2,(mem_filter.mp hg).2⟩

/-- A fixed seed at a fixed socket determines the window from that socket
to the end (it forgets just the `s` earlier positions). -/
theorem seed_bound {H j o s x p D} (hs : s<j) (hD : ∀ z, (H.nb z).card≤D) {T : Finset Lab}
    (ht : T ⊆ paths H j o) : let a := j-(s+1); let S := fiber T (arc s o) (directed (phase s o) x p)
    S.card ≤ (S.image (window (s+1) a)).card * D^s := by
  intro a S; apply fiber_upper S (window (s+1) a) _ (fun _ hf ↦ mem_image_of_mem _ hf)
  intro v hv; obtain ⟨f,hf,ev⟩ := mem_image.mp hv
  have eq (g) (hg : g∈S) : g s=x := (directed_inj (mem_filter.mp hg).2).1
  have sub : (S.filter fun g ↦ window (s+1) a g = v) ⊆ fiber (paths H j o) (window s (j-s)) (window s (j-s) f) := by
    intro g hg; obtain ⟨hg,eg⟩ := mem_filter.mp hg
    refine mem_filter.mpr ⟨ht (mem_filter.mp hg).1,?_⟩; funext i; by_cases hi : i≤j-s
    · simp only [window_at _ hi]; cases i with
      | zero => simp [eq g hg,eq f hf]
      | succ i =>
        have hia : i≤a := by dsimp [a]; omega
        simpa only [window_at _ hia,show s+1+i=s+(i+1) by omega] using congrFun (eg.trans ev.symm) i
    · simp [window,hi]
  apply (card_le_card sub).trans
  simpa only [Nat.sub_sub_self hs.le] using window_count (H:=H) (o:=o) (s.add_sub_of_le hs.le).le hD Subset.rfl (window s (j-s) f)

/-- Pigeonhole over a common suffix, not over the endpoint alone. -/
theorem common_seed {α : Type*} {K c D b R : ℕ} (hd : 0<D) (hR : c*K*b<R)
    (P : Finset α) (A : Fin R → Finset α) (hu : P.card≤K*D) (hs : ∀ i, A i ⊆ P)
    (hm : ∀ i, D ≤ c*(A i).card) : ∃ v∈P, ∃ r : Fin b ↪ Fin R, ∀ i, v∈A (r i) := by
  classical
  let use (v : α) := univ.filter fun i ↦ v∈A i
  have hsum : (∑ i, (A i).card) = ∑ v∈P, (use v).card := by
    have he (i) : A i = P.filter (· ∈ A i) := by ext v; simp; exact fun hv ↦ hs i hv
    calc _ = ∑ i, (P.filter (· ∈ A i)).card := sum_congr rfl (fun i _ ↦ congrArg card (he i))
         _ = _ := by simp only [use,card_filter]; rw [sum_comm]
  have hm' := sum_le_sum (s:=univ) (fun i _ ↦ hm i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,hsum] at hm'
  have pick : ∃ v∈P, b ≤ (use v).card := by
    by_contra! h
    have hb : (∑ v∈P, (use v).card) ≤ P.card*b := by simpa using sum_le_sum (fun v hv ↦ (h v hv).le)
    have hr := hm'.trans (Nat.mul_le_mul_left c (hb.trans (Nat.mul_le_mul_right b hu)))
    exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right hR hd)) (by simpa [mul_assoc,mul_comm,mul_left_comm] using hr)
  obtain ⟨v,hv,q⟩ := pick
  let r := ((Fin.castLEEmb q).trans (use v).equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
  exact ⟨v,hv,r,fun i ↦ (mem_filter.mp ((use v).equivFin.symm (Fin.castLEEmb q i)).property).2⟩

end
end SC.Long
