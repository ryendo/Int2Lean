function C = intlab_sum(path)
% In an initialized INTLAB session, run from the repository root:
% addpath('interop/intlab', 'examples'); intlab_sum('square-sum.toml');
A = [infsup(1.5, 1.501), infsup(2.5, 2.501);
     infsup(3.5, 3.501), infsup(4.5, 4.501)];
B = [infsup(-0.001, 0),  infsup(0.499, 0.5);
     infsup(1.499, 1.5), infsup(2.999, 3)];
C = A + B;

[fid, message] = fopen(path, 'wt');
if fid == -1, error('%s', message); end
cleanup = onCleanup(@() fclose(fid));
fprintf(fid, 'operation = "add"\nname = "SquareSum"\n');
labels = {'A', 'B', 'result'};
matrices = {A, B, C};
for k = 1:numel(labels)
    fprintf(fid, '[%s]\n', labels{k});
    intval2lean_write_value(fid, matrices{k});
end
end
