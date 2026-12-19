# 双积分漂移的精确化简

取 [A13 判据](VOLTERRA_A13.md) 的初始律。假设 $a$ 的边缘密度是紧支撑的 $C^4$ 样条，$1\le a\le\pi$，$0\le d\le a-1$，$\mathbb E\sum_{k\ge1}|c_k|<\infty$。另假设 $\int_1^\infty r|E(r)|dr<\infty$，例如 A12 的全距离估计保证了这一点。则
$$
 \int_1^\infty E=0,\qquad
 -\int_1^\infty r E(r)dr
 =\frac13-\mathbb E\left[\frac{a}{12}+\frac{d^2}{4a}+
                  \frac{\zeta(3)}{4a^3}\right]=:\gamma .              \tag{2}
$$
A13 的 $V=E-Pe$ 有相同两式，因 $Pe$ 是有限二阶差分的积分。特别地，判据中的 $U$ 在无穷远的原函数部分趋于 $3\gamma/D^2$。由于 $V$ 可积，若 $\gamma\ne0$，(1) 第二式一定失败。

**证明。** 在 $r>0$ 先把目标半径密度的一半写为 $r$，最后减去 $0<r<1$ 的 $r$。对于 $\lambda>0$，同行项的 Laplace 变换由 A12 主文第二节等于
$$
 \mathbb E\left[\frac{1+\cosh(\lambda d)}{2(e^{\lambda a}-1)}
  +\frac{1-\cosh(\lambda d)}2\sum_{k\ge1}c_k e^{-k\lambda a}\right]
 =\frac{\mathbb E(1/a)}\lambda-\frac12+
 \lambda\mathbb E\left(\frac a{12}+\frac{d^2}{4a}\right)+O(\lambda^2).
$$
最后的和项用平均绝对可和界。由 A12 附录第五节对跨行项的 Poisson 求和，跨行密度为
$$ r-\mathbb E(1/a)+2r\sum_{\ell\ge1}\mathbb E J_0(2\ell r a) . $$
此式对任意 $r>0$ 成立。两次 Bessel 分部积分给出 $|\mathbb E J_0(2\ell r a)|\le C\min(1,(\ell r)^{-2})$，故乘 $r e^{-\lambda r}$ 后可交换求和与积分。角平均先积分 $e^{-\lambda r}\cos(br\cos\theta)$，再以 $\tan\theta$ 换元，得 $(\lambda^2+b^2)^{-1/2}$。对 $\lambda$ 取负导数给出 $r J_0(br)$ 的变换。于是跨行变换为
$$
 \lambda^{-2}-\mathbb E(1/a)/\lambda+
 \sum_{\ell\ge1}\mathbb E\frac{2\lambda}{(\lambda^2+4\ell^2 a^2)^{3/2}}
 =\lambda^{-2}-\mathbb E(1/a)/\lambda+
 \lambda\,\mathbb E\frac{\zeta(3)}{4a^3}+O(\lambda^3).
$$
从 $\lambda^{-2}$ 减去同行、跨行和 $\int_0^1 re^{-\lambda r}dr=1/2-\lambda/3+O(\lambda^2)$，恰余 $\lambda\gamma+O(\lambda^2)$。用一阶绝对矩在零处求右导数即得 (2)。

**精确混合办法。** 允许两组初始律用同一组 $A,D,I$，预留密度下界可不同。假设 $\gamma_1\le0\le\gamma_2$，两值不同时取第一组混合权 $\gamma_2/(\gamma_2-\gamma_1)$，同为零时任选一组。对每组分别把 (1) 中的 $U$ 换为
$$
 U_{\rm tail}(r)=V(r)-\frac9{4D}\int_r^\infty V(u)du+
                    \frac3{D^2}\int_r^\infty (u-r)V(u)du,\qquad r\ge1 .
$$
若每组分别通过这个修改后的两个检验，端点成立。因为 $U-U_{\rm tail}=3\gamma/D^2$，混合后消去常数，再由三角不等式对两个上界和两项预留密度取同样凸组合即可。此法只需证明 $\gamma$ 的相反符号，消除了用浮点数强求超越数恒等式的问题。仍要在整个半轴验证修改的 (1)。
