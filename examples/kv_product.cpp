#include <iostream>
#include <kv/interval.hpp>
#include <kv/rdouble.hpp>
#include "../interop/kv/intval2lean.hpp"

int main() {
    using I = kv::interval<double>;
    const I a[] = {I(1., 2.), I(-1., 1.)};
    const I b[] = {I(2.), I(3.)};
    const I product = a[0] * b[0] + a[1] * b[1];

    std::cout << "operation = \"mul\"\nname = \"ExternalProduct\"\n[A]\n";
    intval2lean::write_dense(std::cout, 1, 2, [&](auto, auto j) { return a[j]; });
    std::cout << "[B]\n";
    intval2lean::write_dense(std::cout, 2, 1, [&](auto i, auto) { return b[i]; });
    std::cout << "[result]\n";
    intval2lean::write_dense(std::cout, 1, 1, [&](auto, auto) { return product; });
    return std::cout.flush() ? 0 : 1;
}
