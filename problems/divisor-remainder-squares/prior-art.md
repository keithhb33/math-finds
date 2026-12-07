# Prior-art check

Checked December 6, 2026 (US Eastern). I found the original conjecture and a partial solution. I found no earlier complete proof in the sources searched. This is a bounded search of public material, and priority remains unverified.

## What was already public

On October 18, 2026, the Mathematics Stack Exchange user **pie** asked whether every integer greater than 13 admits a smaller positive integer whose divisors give a nontrivial square sum of remainders. The post reports testing through 10,000,000. The live Stack Exchange API returned zero answers, two comments, and zero linked questions. [Original question](https://math.stackexchange.com/q/5152147) · [Answer records](https://api.stackexchange.com/2.3/questions/5152147/answers?site=math) · [Comment records](https://api.stackexchange.com/2.3/questions/5152147/comments?site=math&filter=withbody)

Both comments were by **lulu** on October 18. The first notes periodicity in the first argument. The second gives the main reduction: if a prime greater than 3 divides $x-4$, choosing that prime for $y$ gives remainder sum 4. This leaves the cases in which all prime factors of $x-4$ belong to $\{2,3\}$. [Periodicity comment](https://math.stackexchange.com/questions/5152147/#comment11127625_5152147) · [Prime-divisor comment](https://math.stackexchange.com/questions/5152147/#comment11127632_5152147)

## Other sources checked

- Searched the web using the original title, `"sum of modular remainders"`, the exception set `"2,3,4,5,6,13"` with `remainders` and `divisors`, and variants combining `sum of remainders`, `divisors of y`, and `perfect square`. Searches targeting arXiv, OEIS, MathOverflow, and Left to Solve surfaced no complete proof. A search of the original author's Math Stack Exchange posts returned one other question, about summing remainders over every smaller integer. [Author's other question](https://math.stackexchange.com/q/5151472)
- Queried Stack Exchange's advanced search on Mathematics and MathOverflow for `"sum of modular remainders"`. Only the original question appeared. GitHub's public issue and pull-request search returned zero matches for the literal MSE URL, `"mse-5152147"`, and `"perfect square sum of modular remainders"`. Searches for `"modular remainders"` within the Left to Solve and TrureTuring repositories returned unrelated issues. Those searches cover indexed issues and pull requests, not all code.
- Queried Crossref and OpenAlex with the original title and reviewed the five highest-ranked titles from each. A related-looking result concerns when $d+n/d$ is a square for a divisor $d$ of $n$. It counts pairs of complementary divisors, a different arithmetic condition. [Authors' description](https://www2.cms.math.ca/Events/winter23/abs/pdf/ajd-abr.pdf)
