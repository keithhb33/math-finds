# A polynomial-time algorithm for i-Mark({1, 3}, {2, 3})

Let $G(v)$ be the Sprague–Grundy value of a heap $v$. At positive $v$, its options are $v-1$, $v-3$ if nonnegative, and $v/d$ when $d\in\{2,3\}$ divides $v$. At zero there are no options. The following algorithm computes $G(n)$ for binary input $n$ using $O((1+\log n)^2)$ distinct recursive heap queries. Its proof also establishes restricted-seed coalescence on one arithmetic progression independently of the uniform 26-step result.

**Parities.** All even heaps at least 4 have positive value. All heaps at least 7 congruent to $1$ or $5$ modulo $6$ have value zero. Direct application of the recurrence gives the values through 11 as $0,1,0,2,3,1,3,0,2,0,2,0$. For the induction step at an even heap at least 12, use a subtraction option congruent to $1$ or $5$ modulo $6$. For residues $0,2,4$ take the subtractions $1,1,3$, respectively. For the claimed odd heaps, only the two subtraction options exist, and both are even and positive.

**An exact starting triple.** Let $h\ge1$ and $s=54h+6$. One has

$$
(G(s+3),G(s+4),G(s+5))
  = (0,\operatorname{mex}\{0,G((s+4)/2)\},0).
$$

Indeed, $G(18h+3)>0$ because division by $3$ reaches $6h+1$, of value zero. The two subtraction options of $s+3$ are positive even heaps and its division by $3$ reaches $18h+3$. Thus $G(s+3)=0$. At $s+4$ both subtraction options have value zero, and division by $2$ is the only division. Finally $s+5\equiv5\pmod6$. The same three outputs follow from every proposed restricted seed $(a,0,b)$ with $a,b>0$ and true division options. The first output uses that both guessed subtraction values are positive. The third uses that the second output and the seed's last value are positive. Three consecutive matching outputs perpetuate equality because the longest subtraction is 3.

**Evaluation.** Precompute $G(0),\ldots,G(64)$ directly. For any requested $v\ge65$ use $h=\lfloor(v-11)/54\rfloor$ and $s=54h+6$. Then $h\ge1$ and $5\le v-s\le58$. Initialize the triple at $s+3,s+4,s+5$ from the displayed formula, including its single recursive division query. For $x=s+6,\ldots,v$, use the defining mex recurrence with the two already known subtraction values and recursively evaluated divisions. The interval is empty if $v=s+5$. All recursive queries are strictly smaller than $v$, so correctness follows by strong induction. The accompanying code traverses the dependency graph iteratively and computes each requested heap once in increasing order.

**Complexity.** Each dependency of a current heap $v$ has the form $w=(v-t)/d$ with $d\in\{2,3\}$, integral quotient and $0\le t\le54$. For the initialization query $t=v-(s+4)\le54$; subsequent queries satisfy $t\le52$. Along a path of recursive queries let $P=2^a3^b$ be the product of its selected divisors, and $B=\lfloor n/P\rfloor$. Then $0\le B-v\le54$. This holds at the root. If it holds at $v$, then the child satisfies

$$
\left\lfloor\frac{n}{Pd}\right\rfloor-w
=\left\lfloor\frac{(B-v)+t}{d}\right\rfloor\in[0,54].
$$

Every reached heap in this recursion is positive, so $P\le n$. There are at most $(1+\lfloor\log_2 n\rfloor)(1+\lfloor\log_3 n\rfloor)$ candidate exponent pairs and at most 55 heaps per pair. Each heap involves at most 54 mex updates and a constant number of divisions by fixed integers. For a deterministic implementation, store visited heap indices in a binary trie, traversing the at most $L=\lceil\log_2(n+2)\rceil$ digits for membership, and evaluate nodes in postorder. This takes $O(L^3)$ word operations with bit-level arithmetic charged $O(L)$ per heap, where addresses use $O(\log L)$ bits. Even charging $O(\log L)$ bit operations per trie step yields $O(L^3\log L)$ time by this model. A simpler implementation using linear lookup and schoolbook integer comparison also gives a polynomial bound, $O(L^5)$, without a trie. The Python implementation uses standard sets and dictionaries and avoids call-stack depth limits.
